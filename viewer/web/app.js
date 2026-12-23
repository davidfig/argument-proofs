import { buildLibrary } from './data.js'
import { openedBody, render, longDate } from './views.js'

const page = document.querySelector('#page')
const search = document.querySelector('#search')
const notice = document.querySelector('#notice')
const help = document.querySelector('#help')
const TITLE = 'Argument library'

let lib = null
let raw = ''
let current = null
let open = new Set()

const here = () => location.pathname + location.search
// What's open and how far down the reader was belong to the history entry, so Back returns to the same place.
const remember = () => history.replaceState({ open: [...open], folds: folds(), scroll: scrollY }, '')
// The plain folds ("6 parts", "In Lean"), each known by its label, what it sits under, and which copy it is,
// since an argument can be listed twice on a page.
const foldLabel = (fold) => {
  const under = fold.closest('li, article, section')
  const first = under?.querySelector('a[href], .opener')
  return `${fold.querySelector('summary').textContent}|${first?.dataset.path ?? first?.getAttribute('href') ?? ''}`
}
const eachFold = (visit) => {
  const seen = new Map()
  for (const fold of page.querySelectorAll('details')) {
    const label = foldLabel(fold)
    const copy = seen.get(label) ?? 0
    seen.set(label, copy + 1)
    visit(fold, `${label}|${copy}`)
  }
}
const folds = () => {
  const state = {}
  eachFold((fold, key) => { state[key] = fold.open })
  return state
}

function draw({ scroll = null, focus = false, unfold = null } = {}) {
  if (!lib) return
  const before = spots()
  current = render(lib, here(), { open })
  page.innerHTML = current.body
  if (unfold) eachFold((fold, key) => { fold.open = unfold[key] ?? fold.open })
  document.title = current.title === TITLE ? TITLE : `${current.title} · ${TITLE}`
  for (const a of document.querySelectorAll('.bar nav a')) {
    if (a.dataset.section === current.section) a.setAttribute('aria-current', 'page')
    else a.removeAttribute('aria-current')
  }
  if (document.activeElement !== search) search.value = current.search ? new URLSearchParams(location.search).get('q') ?? '' : ''
  if (focus) page.querySelector('h1')?.focus({ preventScroll: true })
  drawMap()
  const target = location.hash && document.getElementById(decodeURIComponent(location.hash.slice(1)))
  if (scroll !== null) scrollTo(0, scroll)
  else if (target) target.scrollIntoView({ block: 'center' })
  else scrollTo(0, 0)
  if (before) fly(before)
}
function go(url, { replace = false, focus = true } = {}) {
  if (!replace) remember()
  open = new Set()
  // Regrouping keeps the reader where they are, so they can watch the arguments move.
  const regroup = location.pathname === '/groups' && new URL(url, location.href).pathname === '/groups'
  const scroll = regroup ? scrollY : null
  history[replace ? 'replaceState' : 'pushState']({ open: [], scroll: scroll ?? 0 }, '', url)
  draw({ focus: focus && !regroup, scroll })
}

// ---- Opening things in place ----

function toggle(button, want = button.getAttribute('aria-expanded') !== 'true') {
  const { path } = button.dataset
  const body = button.closest('li').querySelector(':scope > .body, :scope > div > .body')
  if (want) open.add(path)
  else open.delete(path)
  if (want && !body.innerHTML.trim()) body.innerHTML = openedBody(lib, button.dataset, open)
  body.hidden = !want
  button.setAttribute('aria-expanded', String(want))
  remember()
}

// ---- Regrouping: every argument flies from where it was to where it is now ----

const still = matchMedia('(prefers-reduced-motion: reduce)')
// Where each argument's chip is on the page, keyed by its id and which copy it is (one argument can be in several groups).
function spots() {
  if (!page.querySelector('.groups')) return null
  const at = new Map()
  for (const el of page.querySelectorAll('.chips a[data-id]')) {
    const box = el.getBoundingClientRect()
    const list = at.get(el.dataset.id) ?? []
    list.push({ x: box.left + scrollX, y: box.top + scrollY })
    at.set(el.dataset.id, list)
  }
  return at
}
function fly(before) {
  if (still.matches || !page.querySelector('.groups')) return
  const seen = new Map()
  let n = 0
  for (const el of page.querySelectorAll('.chips a[data-id]')) {
    const copy = seen.get(el.dataset.id) ?? 0
    seen.set(el.dataset.id, copy + 1)
    const was = before.get(el.dataset.id)
    const box = el.getBoundingClientRect()
    const delay = Math.min(n++ * 6, 240)
    // A copy that wasn't there before pops out of the first copy that was.
    const from = was?.[copy] ?? was?.[0]
    if (!from) {
      el.animate([{ transform: 'scale(.3)', opacity: 0 }, { transform: 'none', opacity: 1 }], { duration: 380, delay: delay + 120, easing: 'cubic-bezier(.2,.9,.3,1.25)', fill: 'backwards' })
      continue
    }
    const dx = from.x - (box.left + scrollX)
    const dy = from.y - (box.top + scrollY)
    if (Math.abs(dx) + Math.abs(dy) < 1) continue
    el.animate([{ transform: `translate(${dx}px, ${dy}px)` }, { transform: 'none' }], { duration: 520, delay, easing: 'cubic-bezier(.25,.9,.3,1.08)', fill: 'backwards' })
  }
}

// ---- The map's lines ----

let mapSize = null
function drawMap() {
  mapSize?.disconnect()
  const map = page.querySelector('.map')
  if (!map) return
  const svg = map.querySelector('svg')
  const spots = new Map([...map.querySelectorAll('[data-key]')].map((el) => [el.dataset.key, el]))
  const edges = [...map.querySelectorAll('i[data-from]')].map((el) => ({ ...el.dataset }))
  const lay = () => {
    const box = map.getBoundingClientRect()
    svg.setAttribute('viewBox', `0 0 ${box.width} ${box.height}`)
    svg.replaceChildren(...edges.map((edge) => {
      const a = spots.get(edge.from).getBoundingClientRect()
      const b = spots.get(edge.to).getBoundingClientRect()
      const line = document.createElementNS('http://www.w3.org/2000/svg', 'path')
      const stacked = b.left < a.right
      const [x1, y1, x2, y2] = stacked
        ? [a.left + 14 - box.left, a.bottom - box.top, b.left - box.left, b.top + b.height / 2 - box.top]
        : [a.right - box.left, a.top + a.height / 2 - box.top, b.left - box.left, b.top + b.height / 2 - box.top]
      const mid = (x2 - x1) / 2
      line.setAttribute('d', stacked ? `M${x1} ${y1}C${x1 - 22} ${y1 + 20} ${x2 - 22} ${y2} ${x2} ${y2}` : `M${x1} ${y1}C${x1 + mid} ${y1} ${x2 - mid} ${y2} ${x2} ${y2}`)
      line.setAttribute('class', `g-${edge.group}`)
      edge.line = line
      return line
    }))
  }
  const point = (key) => {
    const near = new Set([key])
    if (key && key !== 'self') {
      const reach = (from, side, next) => {
        for (const edge of edges) if (edge[side] === from) { near.add(edge[next]); near.add(edge); reach(edge[next], side, next) }
      }
      reach(key, 'from', 'to')
      reach(key, 'to', 'from')
    }
    const on = near.size > 1
    map.classList.toggle('pointing', on)
    for (const [k, el] of spots) el.classList.toggle('near', on && near.has(k))
    for (const edge of edges) edge.line?.classList.toggle('near', on && near.has(edge))
  }
  const keyOf = (event) => event.target.closest?.('[data-key]')?.dataset.key ?? null
  map.addEventListener('pointerover', (event) => point(keyOf(event)))
  map.addEventListener('pointerleave', () => point(null))
  map.addEventListener('focusin', (event) => point(keyOf(event)))
  map.addEventListener('focusout', () => point(null))
  mapSize = new ResizeObserver(lay)
  mapSize.observe(map)
  lay()
}

// ---- Mouse and keyboard ----

document.addEventListener('click', (event) => {
  const opener = event.target.closest('button.opener')
  if (opener) return toggle(opener)
  const a = event.target.closest('a[href]')
  if (!a || event.defaultPrevented || event.button || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return
  if (a.target || a.origin !== location.origin) return
  event.preventDefault()
  if (a.classList.contains('skip')) return page.querySelector('h1')?.focus()
  go(a.getAttribute('href'))
})
addEventListener('popstate', (event) => {
  open = new Set(event.state?.open ?? [])
  draw({ scroll: event.state?.scroll ?? null, unfold: event.state?.folds })
})
document.addEventListener('toggle', (event) => { if (event.target.tagName === 'DETAILS') remember() }, true)
let scrolled = 0
addEventListener('scroll', () => { clearTimeout(scrolled); scrolled = setTimeout(remember, 150) }, { passive: true })

let typing = 0
search.addEventListener('input', () => {
  clearTimeout(typing)
  typing = setTimeout(() => go(`/search?q=${encodeURIComponent(search.value)}`, { replace: location.pathname === '/search', focus: false }), 90)
})
search.form.addEventListener('submit', (event) => {
  event.preventDefault()
  clearTimeout(typing)
  go(`/search?q=${encodeURIComponent(search.value)}`, { replace: location.pathname === '/search', focus: false })
  page.querySelector('.lines a')?.focus()
})
document.querySelector('#keys').addEventListener('click', () => help.showModal())

const STOPS = '.opener:not(.still), .lines > li > a, .arguments .title, .claim > .says > a, .challenge a, .correction a, .map a'
function step(by) {
  const stops = [...page.querySelectorAll(STOPS)].filter((el) => el.checkVisibility())
  if (!stops.length) return
  const at = stops.indexOf(document.activeElement)
  const next = stops[at < 0 ? (by > 0 ? 0 : stops.length - 1) : Math.min(stops.length - 1, Math.max(0, at + by))]
  next.focus()
  next.scrollIntoView({ block: 'nearest' })
}
addEventListener('keydown', (event) => {
  if (event.metaKey || event.ctrlKey || event.altKey || help.open) return
  const active = document.activeElement
  if (active === search) {
    if (event.key === 'Escape') search.blur()
    else if (event.key === 'ArrowDown') { event.preventDefault(); step(1) }
    return
  }
  const opener = active?.matches?.('button.opener') ? active : null
  const actions = {
    '/': () => { search.focus(); search.select() },
    '?': () => help.showModal(),
    j: () => step(1),
    k: () => step(-1),
    u: () => current?.up && go(current.up),
    Escape: current?.escape && (() => go(current.escape, { focus: false })),
    ...Object.fromEntries(Object.entries(current?.keys ?? {}).map(([key, url]) => [key, () => go(url, { focus: false })])),
    m: () => current?.map && go(current.map),
    ArrowRight: opener && (() => (opener.getAttribute('aria-expanded') === 'true' ? step(1) : toggle(opener, true))),
    ArrowLeft: opener && (() => {
      if (opener.getAttribute('aria-expanded') === 'true') toggle(opener, false)
      else {
        const above = opener.closest('.body')?.closest('li')?.querySelector('button.opener')
        above?.focus()
        above?.scrollIntoView({ block: 'nearest' })
      }
    }),
  }
  if (!actions[event.key]) return
  event.preventDefault()
  actions[event.key]()
})

// ---- Loading, and loading again when the file changes ----

let noticeTimer = 0
function say(text, stay = false) {
  notice.textContent = text
  notice.classList.toggle('on', Boolean(text))
  clearTimeout(noticeTimer)
  if (!stay) noticeTimer = setTimeout(() => notice.classList.remove('on'), 2500)
}
async function load() {
  let text
  try {
    const answer = await fetch('/library.json')
    if (answer.status === 404) {
      if (lib) return say('library.json has gone. Showing the last version.', true)
      page.innerHTML = '<h1>There’s no library yet</h1><p class="lead">Run <code>scripts/library check</code> to write <code>library.json</code>. This page will load it when it appears.</p>'
      return
    }
    text = await answer.text()
    if (text === raw) return say('')
    const next = buildLibrary(JSON.parse(text))
    const first = !lib
    raw = text
    lib = next
    const [date, time] = String(lib.generated ?? '').split('T')
    document.querySelector('#generated').textContent = lib.generated ? `Library written ${longDate(date)}${time ? ` at ${time.slice(0, 5)}` : ''}` : ''
    if (first) return draw({ scroll: history.state?.scroll ?? null, unfold: history.state?.folds })
    // Keep the reader's place and focus while the page is replaced under them.
    const path = document.activeElement?.dataset?.path
    const link = page.contains(document.activeElement) ? document.activeElement.getAttribute('href') : null
    draw({ scroll: scrollY, unfold: folds() })
    if (path) [...page.querySelectorAll('.opener')].find((el) => el.dataset.path === path)?.focus({ preventScroll: true })
    else if (link) [...page.querySelectorAll('a')].find((el) => el.getAttribute('href') === link)?.focus({ preventScroll: true })
    say('Updated with the latest library')
  } catch (error) {
    console.error(error)
    if (lib) say('Couldn’t read the new library.json. Showing the last version.', true)
    else page.innerHTML = '<h1>The library couldn’t be read</h1><p class="lead"><code>library.json</code> may be half written. This page will try again when it changes.</p>'
  }
}
history.scrollRestoration = 'manual'
open = new Set(history.state?.open ?? [])
load()
// The online copy is a snapshot, with no server to listen to.
if (!('snapshot' in document.documentElement.dataset)) {
  const events = new EventSource('/events')
  let dropped = false
  events.onmessage = load
  events.onerror = () => { dropped = true }
  events.onopen = () => { if (dropped) { dropped = false; load() } }
}

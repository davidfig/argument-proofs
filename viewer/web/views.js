// Every page as a function from the library to HTML. Nothing here touches the DOM, so the tests can render them all.
import { html, raw, escape } from './html.js'
import { neighbourhood, HAPPENED, ENDS } from './data.js'

const VERDICTS = {
  follows: ['It follows', 'If the premises are granted, this has to be true. Lean checked it.'],
  fails: ['Something fails', 'An idea, or a step someone relied on, breaks down here. Lean checked it.'],
  splits: ['Two ideas in one', 'One word was covering two different ideas.'],
  breaks: ['Breaks an older idea', 'This showed that something the library used to hold was wrong.'],
  open: ['Left open', "The library doesn't settle this."],
}
const PREMISES = { fact: 'Fact', value: 'Value', meaning: 'Meaning', other: 'Assumed' }
const PREMISE_HELP = {
  fact: 'Something about the world, to go and check', value: 'A judgment about what matters',
  meaning: 'What a word is taken to mean', other: "Nobody has marked this as a fact, a value or a meaning",
}
const ENDINGS = {
  proved: ['Proved', 'nothing left to dig'], fact: ['A fact to check', 'evidence decides this, not logic'],
  value: ['A value', 'people have to judge this'], meaning: ['A meaning', 'it depends what the word means'],
  model: ["Can't be said yet", 'the model has no way to express it'],
}
const STAGES = {
  sketched: ['Sketched', 'written down, not dug into yet'], dug: ['Dug', 'followed down to its roots'],
  challenged: ['Challenged', 'dug into, then attacked by a fresh reader'],
}
const STATUS = {
  accepted: ['Accepted', 'Holds together with every other accepted claim, however the open questions are settled.'],
  contested: ['Contested', "Proved to clash with another claim, so the two can't both be held."],
  open: ['Open', 'Proved to be answerable either way.'],
}
const OUTCOMES = { undecided: 'Waiting for a person', upheld: 'Upheld', rejected: 'Turned down' }
const KIND = { result: 'Result', phrase: 'Idea', case: 'Case', claim: 'Claim', argument: 'Argument', area: 'Area', word: 'Word' }

const plural = (n, one, many = `${one}s`) => `${n} ${n === 1 ? one : many}`
const unique = (items) => [...new Set(items)]

export const href = (item) => {
  if (item.kind === 'word') return `/word/${encodeURIComponent(item.word)}`
  if (item.kind === 'challenge') return `/challenges#${encodeURIComponent(item.id)}`
  if (item.kind === 'correction') return `/corrections#${encodeURIComponent(item.id)}`
  if (item.kind === 'table') return '/words'
  return `/${item.kind}/${encodeURIComponent(item.id)}`
}
const mapHref = (id) => `/map/${encodeURIComponent(id)}`

// The little Markdown that comments use: `code`, *stress* and **strong**. Names in backticks become links.
function prose(lib, text, { links = true } = {}) {
  const parts = String(text ?? '').split(/(`[^`]+`)/)
  return raw(parts.map((part) => {
    if (/^`[^`]+`$/.test(part)) {
      const name = part.slice(1, -1)
      const id = links && lib.resolve(name)
      const code = `<code>${escape(name)}</code>`
      return id ? `<a href="${escape(href(lib.get(id)))}">${code}</a>` : code
    }
    return escape(part)
      .replace(/\*\*(\S(?:[^*]*\S)?)\*\*/g, '<strong>$1</strong>')
      .replace(/(^|[^\w*])\*(\S(?:[^*\n]*\S)?)\*(?![\w*])/g, '$1<em>$2</em>')
      .replace(/\n\s*\n/g, '<br><br>')
  }).join(''))
}
const looksLikeLean = (text) => /[∀∃¬≠≤≥→∧∨↔∈⟨]|\w\.[A-Za-z]\w*|:=|\w_\w/.test(text) && !/[.!?]$/.test(text.trim())

const gone = (id) => html`<span class="gone">${id} <small>(not in the library)</small></span>`
const link = (lib, id, text) => {
  const item = lib.get(id)
  return item ? html`<a href="${href(item)}">${text ?? lib.name(item)}</a>` : gone(id)
}
const section = (label, body, { id, className = '' } = {}) => html`
  <section class="row ${className}" ${id && html`id="${id}"`}><h2>${label}</h2><div>${body}</div></section>`
const verdict = (name) => {
  const [text, help] = VERDICTS[name] ?? [name || 'No verdict', '']
  return html`<span class="verdict v-${VERDICTS[name] ? name : 'open'}" title="${help}">${text}</span>`
}
const status = (name) => {
  const [text, help] = STATUS[name] ?? [name || 'No status', '']
  return html`<span class="status s-${name}" title="${help}">${text}</span>`
}
const stage = (name) => {
  const [text, help] = STAGES[name] ?? [name || 'No stage', '']
  return html`<span class="stage" title="${text}: ${help}">${text}</span>`
}
const crumbs = (items) => items.length > 0 && html`
  <nav class="crumbs" aria-label="Where this belongs"><ol>${items.map((i) => html`<li><a href="${href(i)}">${i.kind === 'word' ? `“${i.word}”` : i.title ?? i.name}</a></li>`)}</ol></nav>`
const inLean = (p) => !showsPremise(p) && looksLikeLean(p.says ?? '')
// Lean stays folded away, along with any premise nobody has put into words.
const lean = (item, assumed = []) => (item.lean || item.file) && html`
  <details class="lean"><summary>In Lean</summary>
    ${assumed.some(inLean) && html`<p>It also assumes, in Lean only:</p><ul class="premises">${assumed.filter(inLean).map((p) => html`<li><code>${p.says}</code></li>`)}</ul>`}
    ${item.lean && html`<pre tabindex="0"><code>${item.lean}</code></pre>`}
    <p class="where">${item.id}${item.file && html`<br>${item.file}${item.line ? `:${item.line}` : ''}`}</p>
  </details>`

function challenge(lib, c, { target = true } = {}) {
  const to = lib.get(c.to)
  return html`
    <article class="challenge o-${c.outcome}" id="${c.id}">
      <p class="tag">${OUTCOMES[c.outcome] ?? c.outcome}</p>
      ${target && html`<p class="against">Against ${to ? html`<a href="${href(to)}">${lib.name(to)}</a> <span class="faint">${KIND[to.kind]?.toLowerCase()}</span>` : gone(c.to)}</p>`}
      <p class="objection">${prose(lib, c.says)}</p>
      ${c.reply ? html`<p class="reply"><b>Reply</b> ${prose(lib, c.reply)}</p>`
        : c.outcome === 'undecided' && html`<p class="reply">Nobody has answered this yet. A person has to decide.</p>`}
    </article>`
}
function correction(lib, c) {
  return html`
    <article class="correction" id="${c.id}">
      <p class="was"><b>Used to say</b> <span>${prose(lib, c.was)}</span></p>
      <p class="now"><b>Now says</b> <span>${prose(lib, c.now)}</span></p>
      <p class="because">Shown by ${lib.get(c.by) ? html`<a href="${href(lib.get(c.by))}">${lib.name(lib.get(c.by))}</a>` : c.by ? gone(c.by) : 'nothing recorded'}${c.brokenBy && html`, in ${link(lib, c.brokenBy)}`}</p>
    </article>`
}
const challengesOn = (lib, id, options) => {
  const found = lib.challengesTo(id)
  return found.length > 0 && section(found.length === 1 ? 'Challenge' : 'Challenges', found.map((c) => challenge(lib, c, { target: false, ...options })))
}

// ---- Digging: anything that can be opened in place -------------------------------------------------------------

const SEP = '>'
const pointer = html`<span class="twist" aria-hidden="true"></span>`

// One thing as a line that opens. `path` is where it sits in the tree and says what's already open above it.
function node(lib, id, path, open) {
  const item = lib.get(id)
  if (!item) return html`<li class="node">${gone(id)}</li>`
  const { text, named } = lib.plain(item)
  if (path.split(SEP).slice(1).includes(id)) {
    return html`<li class="node repeat"><a href="${href(item)}">${lib.name(item)}</a> <span class="faint">(already open above)</span></li>`
  }
  const here = path + SEP + id
  const isOpen = open.has(here)
  const waiting = lib.challengesTo(id).some((c) => c.outcome === 'undecided')
  return html`
    <li class="node k-${item.kind}">
      <button type="button" class="opener" data-path="${here}" data-id="${id}" aria-expanded="${String(isOpen)}">
        ${pointer}<span class="text">${item.kind !== 'result' && html`<b>${lib.name(item)}.</b> `}${named ? html`<span class="named">${text}</span>` : prose(lib, text, { links: false })}${waiting && html` <span class="waiting">challenged</span>`}</span>
      </button>
      <div class="body" ${!isOpen && raw('hidden')}>${isOpen && thingBody(lib, item, here, open)}</div>
    </li>`
}
const GROUPS = [['result', 'Other results'], ['claim', 'Claims'], ['phrase', 'Ideas, as defined'], ['case', 'Cases it was tried on']]
function restsOn(lib, item, path, open) {
  if (!item.uses.length) {
    const assumed = premisesOf(lib, item).length
    return html`<p class="bottom">This is the bottom. ${assumed ? `Nothing else from the library is under it, only the ${assumed === 1 ? 'assumption' : `${assumed} assumptions`} above.` : 'Nothing else from the library is under it.'}</p>`
  }
  const known = new Set(GROUPS.map(([kind]) => kind))
  const groups = GROUPS.map(([kind, label]) => [label, item.uses.filter((id) => lib.get(id)?.kind === kind)])
  groups.push(['Other', item.uses.filter((id) => !known.has(lib.get(id)?.kind))])
  return groups.filter(([, ids]) => ids.length).map(([label, ids]) => html`
    <h4>${label}</h4><ul class="nodes">${ids.map((id) => node(lib, id, path, open))}</ul>`)
}
function premise(lib, p) {
  const kind = PREMISES[p.kind] ? p.kind : 'other'
  return html`<li class="premise p-${kind}"><span class="kind" title="${PREMISE_HELP[kind]}">${PREMISES[kind]}</span>
    <span>${prose(lib, p.says || p.id)}${p.used === false && html` <span class="faint">(the proof never uses this)</span>`}</span></li>`
}
const premisesOf = (lib, item) => lib.stepsBy(item.id)[0]?.step.premises ?? []
// Everything a result assumes, except what's already on show. Says so when some of it is only in Lean.
function assumes(lib, items, { shown = false } = {}) {
  const words = items.filter((p) => !inLean(p) && !(shown && showsPremise(p)))
  const hidden = items.filter(inLean).length
  if (!words.length && !hidden) return ''
  const also = words.length > 0 || (shown && items.some(showsPremise))
  return html`<h3>${shown && items.some(showsPremise) ? 'It also assumes' : 'What it assumes'}</h3>${premises(lib, words)}
    ${hidden > 0 && html`<p class="faint">${also ? 'And ' : ''}${plural(hidden, 'thing')} nobody has put into plain English, under “In Lean”.</p>`}`
}
const premises = (lib, items) => items.length > 0 && html`<ul class="premises">${items.map((p) => premise(lib, p))}</ul>`

function thingBody(lib, item, path, open) {
  const page = html`<p class="own"><a href="${href(item)}">${item.kind === 'result' ? 'Open this result on its own page' : `Open this ${KIND[item.kind]?.toLowerCase()}'s page`}</a></p>`
  const objections = lib.challengesTo(item.id).map((c) => challenge(lib, c, { target: false }))
  if (item.kind === 'result') {
    return html`
      ${lib.plain(item).named && html`<p class="faint">A small helper. Nobody has put it into plain English, so this is its name.</p>`}
      ${objections}${assumes(lib, premisesOf(lib, item))}<h3>What this rests on</h3>${restsOn(lib, item, path, open)}${lean(item, premisesOf(lib, item))}${page}`
  }
  if (item.kind === 'claim') {
    return html`<p>${status(item.status)} ${STATUS[item.status]?.[1]}</p>${objections}${clashes(lib, item)}
      <p class="bottom">A claim is something the library commits to. It's tested against the others, not proved from them.</p>${lean(item)}${page}`
  }
  if (item.kind === 'phrase') {
    return html`${objections}<p class="bottom">This is a definition, so the digging stops here.${item.word && html` It's one of the ideas behind <a href="${href({ kind: 'word', word: item.word })}">“${item.word}”</a>.`}</p>${lean(item)}${page}`
  }
  if (item.kind === 'case') {
    return html`${objections}<p class="bottom">A concrete situation to test ideas on. ${caseVerdict(item)}</p>${lean(item)}${page}`
  }
  return html`${objections}${page}`
}
function stepBody(lib, argument, index, path, open) {
  const step = argument.steps[index]
  const result = lib.of(step.by, 'result')
  if (!result) return html`<p class="bottom">The proof behind this step, ${gone(step.by)}, can't be found.</p>`
  return html`
    ${result.says && result.says !== step.says && html`<h3>What was proved</h3><p>${prose(lib, result.says)}</p>`}
    ${lib.challengesTo(result.id).map((c) => challenge(lib, c, { target: false }))}
    ${assumes(lib, step.premises, { shown: true })}
    <h3>What this rests on</h3>${restsOn(lib, result, path + SEP + result.id, open)}
    ${lean(result, step.premises)}<p class="own"><a href="${href(result)}">Open this result on its own page</a></p>`
}
const showsPremise = (p) => ['fact', 'value', 'meaning'].includes(p.kind)

// What goes inside an opener the reader has just opened.
export function openedBody(lib, { path, id, argument, step }, open) {
  if (argument) {
    const found = lib.of(argument, 'argument')
    return found ? stepBody(lib, found, Number(step), path, open).text : ''
  }
  const item = lib.get(id)
  return item ? thingBody(lib, item, path, open).text : ''
}

// ---- Pages -----------------------------------------------------------------------------------------------------

const heading = (title, kicker) => html`${kicker && html`<p class="kicker">${kicker}</p>`}<h1 tabindex="-1">${title}</h1>`

function argumentTree(lib, items, { area, seen = new Set(), depth = 0 } = {}) {
  return html`<ul class="arguments">${items.map((a) => {
    if (seen.has(a.id)) return ''
    const inside = new Set(seen).add(a.id)
    const parts = lib.partsOf(a.id).filter((p) => !inside.has(p.id))
    const waiting = lib.challengesAround(a).filter((c) => c.outcome === 'undecided').length
    const parent = depth === 0 && lib.of(a.partOf, 'argument')
    return html`<li>
      <a class="title" href="${href(a)}">${a.title || lib.name(a)}</a>
      ${waiting > 0 && html`<span class="waiting">${waiting === 1 ? 'a challenge is waiting' : `${waiting} challenges are waiting`}</span>`}
      ${a.question && html`<p>${prose(lib, a.question, { links: false })}</p>`}
      ${parent && html`<p class="faint">Part of <a href="${href(parent)}">${parent.title}</a></p>`}
      ${depth > 0 && a.area !== area && lib.get(a.area) && html`<p class="faint">In ${lib.get(a.area).title}</p>`}
      ${parts.length > 0 && html`<details ${depth === 0 && parts.length <= 6 && items.length <= 6 && raw('open')}><summary>${plural(parts.length, 'part')}</summary>${argumentTree(lib, parts, { area, seen: inside, depth: depth + 1 })}</details>`}
    </li>`
  })}</ul>`
}

function homePage(lib) {
  const waiting = lib.challenges.filter((c) => c.outcome === 'undecided')
  const recent = [...lib.corrections].sort((a, b) => String(b.date).localeCompare(String(a.date))).slice(0, 3)
  const SHOWN = 6
  const areas = lib.areas.map((area) => ({ area, roots: lib.rootsIn(area.id), all: lib.arguments.filter((a) => a.area === area.id).length }))
    .sort((a, b) => b.all - a.all)
  return { title: 'Argument library', body: html`
    <div class="intro">${heading('Arguments, taken apart')}
      <p class="lead">Each one is split into steps, and a proof checker has tested every step. Open an argument, then open any step to see what it rests on, all the way down.</p></div>
    ${waiting.length > 0 && html`<aside class="attention"><h2>${waiting.length === 1 ? 'One challenge is' : `${waiting.length} challenges are`} waiting for a person</h2>
      ${waiting.slice(0, 3).map((c) => challenge(lib, c))}${waiting.length > 3 && html`<p><a href="/challenges">See all ${waiting.length}</a></p>`}</aside>`}
    ${lib.arguments.length === 0 && html`<p>There are no arguments in the library yet.</p>`}
    ${areas.map(({ area, roots, all }) => html`<section class="row area"><div class="gutter"><h2><a href="${href(area)}">${area.title}</a></h2><p class="faint">${plural(all, 'argument')}</p></div>
      <div><p class="question">${area.question}</p>
      ${roots.length ? argumentTree(lib, roots.slice(0, SHOWN), { area: area.id }) : html`<p class="faint">No arguments here yet. ${area.claims.length + area.cases.length > 0 && 'It has ideas and cases that other areas use.'}</p>`}
      ${roots.length > SHOWN && html`<p><a href="${href(area)}">All ${all} arguments in ${area.title}</a></p>`}</div></section>`)}
    ${lib.homeless.length > 0 && section('No area', argumentTree(lib, lib.homeless))}
    ${recent.length > 0 && section('Lately corrected', html`${recent.map((c) => correction(lib, c))}<p><a href="/corrections">All ${plural(lib.corrections.length, 'correction')}</a></p>`)}` }
}

const lines = (lib, items, { kind = false } = {}) => html`<ul class="lines">${items.map((item) => {
  const { text, named } = lib.plain(item)
  return html`<li><a href="${href(item)}">${item.kind === 'result' && !named ? prose(lib, text, { links: false }) : lib.name(item)}</a>
    ${kind && html`<span class="faint">${KIND[item.kind]?.toLowerCase()}</span>`}${item.kind === 'claim' && status(item.status)}
    ${item.kind !== 'result' && !named && html`<p>${prose(lib, text)}</p>`}</li>`
})}</ul>`
const found = (lib, ids, kind) => ids.map((id) => lib.of(id, kind)).filter(Boolean)

function areaPage(lib, area) {
  const phrases = found(lib, area.phrases, 'phrase')
  const cases = found(lib, area.cases, 'case')
  const claims = found(lib, area.claims, 'claim')
  const roots = lib.rootsIn(area.id)
  const words = unique(phrases.map((p) => p.word).filter(Boolean))
  return { title: area.title, body: html`
    <nav class="crumbs" aria-label="Where this belongs"><ol><li><a href="/">All areas</a></li></ol></nav>
    ${heading(area.title, 'Area')}<p class="lead">${area.question}</p>${challengesOn(lib, area.id)}
    ${section('Arguments', roots.length ? argumentTree(lib, roots, { area: area.id }) : html`<p class="faint">No arguments here yet.</p>`)}
    ${area.knobs.length > 0 && section('Open questions', html`<p>The library doesn't answer these. Every claim here has to hold whichever way they go.</p><ul>${area.knobs.map((k) => html`<li>${prose(lib, k.says || k.name)}</li>`)}</ul>`)}
    ${words.length > 0 && section('Words', html`<ul class="lines">${words.map((word) => html`<li><a href="${href({ kind: 'word', word })}">“${word}”</a> <span class="faint">${plural(lib.phrasesFor(word).length, 'idea')}</span></li>`)}</ul>`)}
    ${claims.length > 0 && section('Claims', lines(lib, claims))}
    ${cases.length > 0 && section('Cases', lines(lib, cases))}` }
}

function argumentPage(lib, a, { open }) {
  const area = lib.of(a.area, 'area')
  const parts = lib.partsOf(a.id)
  const around = lib.challengesAround(a)
  const waiting = around.filter((c) => c.outcome === 'undecided')
  const settled = around.filter((c) => c.outcome !== 'undecided')
  const caused = lib.correctionsFrom(a.id)
  const steps = new Set(a.steps.map((s) => s.by))
  const others = lib.resultsIn(a.id).filter((r) => !steps.has(r.id))
  const leans = a.reuses.filter((id) => lib.challengesTo(id).some((c) => c.outcome === 'undecided') && !waiting.some((c) => c.to === id))
  const s = a.source
  return { title: a.title, up: lib.of(a.partOf, 'argument') ?? area, map: a.id, body: html`
    ${crumbs([area, ...lib.ancestors(a)].filter(Boolean))}
    ${heading(a.title || lib.name(a), html`Argument ${stage(a.stage)}`)}
    ${a.question && html`<p class="lead">${prose(lib, a.question)}</p>`}
    ${(waiting.length > 0 || leans.length > 0) && html`<aside class="attention"><h2>${waiting.length > 1 ? `${waiting.length} challenges are waiting for a person` : waiting.length ? 'A challenge is waiting for a person' : 'It uses something that is being challenged'}</h2>
      ${waiting.map((c) => challenge(lib, c))}
      ${leans.map((id) => html`<p>It uses ${link(lib, id)}, and <a href="${href(lib.challengesTo(id).find((c) => c.outcome === 'undecided'))}">a challenge to that</a> is waiting for a person.</p>`)}</aside>`}
    ${a.says && section('What it says', html`<p class="says">${prose(lib, a.says)}</p>${s && html`<p class="source">${s.url && /^https?:/.test(s.url) ? html`<a href="${s.url}" rel="noreferrer" target="_blank">${s.title || s.url}</a>` : s.title}${s.author && html`, ${s.author}`}${s.date && html`, ${s.date}`}</p>`}`)}
    ${section('Step by step', a.steps.length ? html`<ol class="steps">${a.steps.map((step, i) => {
      const path = `s${i}`
      const isOpen = open.has(path)
      const undecided = lib.challengesTo(step.by).some((c) => c.outcome === 'undecided')
      const text = html`<span class="text">${prose(lib, step.says || 'This step has no description.', { links: false })}</span>`
      return html`<li class="step">${verdict(step.verdict)}
        <div>${step.by ? html`<button type="button" class="opener" data-path="${path}" data-argument="${a.id}" data-step="${i}" aria-expanded="${String(isOpen)}">${text}${pointer}</button>` : html`<p class="opener still">${text}</p>`}
        ${undecided && html`<span class="waiting">challenged</span>`}
        ${premises(lib, step.premises.filter(showsPremise))}
        ${step.by && html`<div class="body" ${!isOpen && raw('hidden')}>${isOpen && stepBody(lib, a, i, path, open)}</div>`}</div></li>`
    })}</ol>` : html`<p class="faint">Nobody has written the steps yet.</p>`)}
    ${section('The best reply', a.opponent ? html`<p class="says">${prose(lib, a.opponent)}</p>` : html`<p class="faint">Nobody has written the other side's best reply yet.</p>`)}
    ${section('Where the digging stopped', a.endings.length ? html`<ul class="endings">${a.endings.map((e) => html`<li><p class="kind">${ENDINGS[e.kind]?.[0] ?? e.kind}${ENDINGS[e.kind] && html` <span class="faint">${ENDINGS[e.kind][1]}</span>`}</p><p>${prose(lib, e.says)}</p></li>`)}</ul>` : html`<p class="faint">No endings are written down yet.</p>`)}
    ${parts.length > 0 && section('Go deeper', html`<p>These arguments take up one piece of this one.</p>${argumentTree(lib, parts, { area: a.area, seen: new Set([a.id, ...lib.ancestors(a).map((x) => x.id)]), depth: 1 })}`)}
    ${caused.length > 0 && section('What it corrected', caused.map((c) => correction(lib, c)))}
    ${settled.length > 0 && section('Challenges settled', settled.map((c) => challenge(lib, c)))}
    ${section('Connections', html`<p><a href="${mapHref(a.id)}">See how it connects to other arguments</a></p>
      ${sharedList(lib, 'It uses', a.reuses)}${sharedList(lib, 'It brought in', a.adds)}
      ${others.length > 0 && html`<details><summary>${plural(others.length, 'more result')} that no step mentions</summary><ul class="nodes">${others.map((r) => node(lib, r.id, 'more', open))}</ul></details>`}`)}` }
}
const sharedList = (lib, label, ids) => ids.length > 0 && html`<details><summary>${label} ${plural(ids.length, 'shared thing')}</summary>
  ${GROUPS.map(([kind, name]) => [name, found(lib, ids, kind)]).filter(([, items]) => items.length).map(([name, items]) => html`<h4>${name === 'Cases it was tried on' ? 'Cases' : name === 'Ideas, as defined' ? 'Ideas' : name}</h4>${lines(lib, items)}`)}
  ${ids.filter((id) => !lib.get(id)).map(gone)}</details>`

const usedByList = (lib, item) => {
  const args = lib.usersOf(item.id)
  return section('Who uses it', args.length ? lines(lib, args) : html`<p class="faint">No argument uses it yet.</p>`)
}
const madeBy = (lib, item) => {
  const owner = lib.madeBy(item)
  return owner && section('Brought in by', html`<p>${link(lib, owner.id)}</p>`)
}

function resultPage(lib, r, { open }) {
  const argument = lib.of(r.argument, 'argument')
  const { text, named } = lib.plain(r)
  const steps = lib.stepsBy(r.id)
  const assumed = premisesOf(lib, r)
  const above = found(lib, r.usedBy, 'result')
  const clash = lib.claims.filter((c) => c.clashProofs.includes(r.id))
  const fixes = lib.correctionsBy(r.id)
  return { title: lib.name(r), up: argument, map: r.id, body: html`
    ${crumbs(argument ? [lib.of(argument.area, 'area'), ...lib.ancestors(argument), argument].filter(Boolean) : [])}
    ${heading(lib.name(r), 'Result')}
    ${named ? html`<p class="faint">A small helper. Nobody has put it into plain English, so all there is to go on is its name and the Lean.</p>` : html`<p class="lead">${prose(lib, text)}</p>`}
    ${steps.map(({ argument: from, step, index }) => section(`Step ${index + 1}`, html`<p>${verdict(step.verdict)}</p>${step.says !== text && html`<p class="says">${prose(lib, step.says)}</p>`}<p class="faint">In <a href="${href(from)}">${from.title}</a></p>`))}
    ${challengesOn(lib, r.id)}
    ${assumed.length > 0 && section('What it assumes', html`${premises(lib, assumed.filter((p) => !inLean(p)))}${assumed.some(inLean) && html`<p class="faint">${plural(assumed.filter(inLean).length, 'thing')} nobody has put into plain English, under “In Lean”.</p>`}`)}
    ${clash.length > 1 && section('What it shows', html`<p>These claims can't all be held:</p>${lines(lib, clash)}`)}
    ${section('What it rests on', restsOn(lib, r, `r${SEP}${r.id}`, open))}
    ${above.length > 0 && section('What rests on it', lines(lib, above))}
    ${fixes.length > 0 && section('What it corrected', fixes.map((c) => correction(lib, c)))}
    ${section('The proof', html`<p>Lean, a proof checker, has checked this.</p>${lean(r, assumed)}`)}` }
}

function tableRows(lib, table, phrases) {
  return table.cases.map((id) => ({ id, item: lib.of(id, 'case'), cells: phrases.map((p) => lib.cell(table, p, id)) }))
    .map((row) => ({ ...row, splits: new Set(row.cells.filter((c) => c !== null)).size > 1, same: !row.cells.includes(null) && new Set(row.cells).size === 1 }))
}
const cell = (value) => value === null ? html`<td class="c-none"><span title="Not worked out">?</span></td>`
  : value ? html`<td class="c-yes">Yes</td>` : html`<td class="c-no">No</td>`
function caseTable(lib, table, phrases) {
  const rows = tableRows(lib, table, phrases).sort((a, b) => b.splits - a.splits)
  const same = rows.filter((r) => r.same).length
  return html`<div class="scroll" tabindex="0" role="region" aria-label="Cases against ideas"><table>
    <thead><tr><th scope="col">Is it true in this case?</th>${phrases.map((p) => html`<th scope="col">${link(lib, p)}</th>`)}</tr></thead>
    <tbody>${rows.map((row) => html`<tr class="${row.splits ? 'splits' : row.same ? 'same' : ''}"><th scope="row">${link(lib, row.id)}${row.item && html`<p>${prose(lib, row.item.says, { links: false })}</p>`}</th>${row.cells.map(cell)}</tr>`)}</tbody>
  </table></div>${phrases.length > 1 && same > 0 && html`<p class="faint">${same === rows.length ? 'No case here tells these ideas apart.' : `The faded ${same === 1 ? 'row gets' : 'rows get'} the same answer from every idea, so ${same === 1 ? "it doesn't" : "they don't"} tell them apart.`}</p>`}`
}
// The idea it's hardest to tell this one from, and the cases that do it.
function nearest(lib, table, id, phrases) {
  const others = phrases.filter((p) => p !== id).map((p) => ({ p, apart: lib.differences(table, id, p) })).sort((a, b) => a.apart.length - b.apart.length)
  return others[0]
}

function wordPage(lib, word) {
  const phrases = lib.phrasesFor(word)
  const tables = lib.tables.map((table) => ({ table, ids: table.phrases.filter((p) => phrases.some((x) => x.id === p)) })).filter(({ ids }) => ids.length)
  const area = lib.of(phrases[0].area, 'area')
  return { title: `“${word}”`, up: area, body: html`
    ${crumbs([area].filter(Boolean))}
    ${heading(`“${word}”`, 'Word')}
    <p class="lead">${phrases.length === 1 ? 'The library has one precise idea behind this word.' : `${phrases.length} different ideas sit behind this word. People who seem to disagree may be using different ones.`}</p>
    <p><a href="${walkHref(word)}">Walk from this idea</a> <span class="faint">to the ideas it’s used with</span></p>
    ${section(phrases.length === 1 ? 'The idea' : 'The ideas', html`<ol class="ideas">${phrases.map((p) => {
      const inTable = tables.find(({ ids }) => ids.includes(p.id))
      const near = inTable && nearest(lib, inTable.table, p.id, inTable.ids)
      const users = lib.usersOf(p.id)
      const waiting = lib.challengesTo(p.id).filter((c) => c.outcome === 'undecided')
      return html`<li><h3><a href="${href(p)}">${lib.name(p)}</a></h3><p>${prose(lib, p.says)}</p>
        ${waiting.map((c) => challenge(lib, c, { target: false }))}
        ${near && html`<p class="near">${near.apart.length ? html`Closest to <a href="${href(lib.get(near.p))}">${lib.name(lib.get(near.p))}</a>. They part over ${near.apart.map((c, i) => html`${i > 0 && (i === near.apart.length - 1 ? ' and ' : ', ')}${link(lib, c)}`)}.` : html`No case worked out so far tells it apart from <a href="${href(lib.get(near.p))}">${lib.name(lib.get(near.p))}</a>.`}</p>`}
        ${phrases.length > 1 && tables.length > 0 && !inTable && html`<p class="near">Not in the table below, so no case compares it with the others.</p>`}
        ${users.length > 0 ? html`<details class="users"><summary>Used by ${plural(users.length, 'argument')}</summary>${lines(lib, users)}</details>` : html`<p class="faint">No argument uses it yet.</p>`}</li>`
    })}</ol>`)}
    ${tables.length ? tables.map(({ table, ids }) => html`<section class="wide"><h2>The cases that tell them apart</h2>${caseTable(lib, table, ids)}</section>`)
      : phrases.length > 1 && section('Cases', html`<p class="faint">Nobody has tried these ideas on the same cases yet.</p>`)}` }
}

function phrasePage(lib, p) {
  const answers = lib.tablesWith(p.id).flatMap((t) => t.cases.map((c) => ({ c, value: lib.cell(t, p.id, c) })))
  const group = (value) => answers.filter((a) => a.value === value)
  const word = p.word && { kind: 'word', word: p.word }
  return { title: lib.name(p), up: word || lib.of(p.area, 'area'), map: p.id, body: html`
    ${crumbs([lib.of(p.area, 'area'), word].filter(Boolean))}
    ${heading(lib.name(p), p.word ? html`One idea behind “${p.word}”` : 'Idea')}
    <p class="lead">${prose(lib, p.says)}</p>
    ${challengesOn(lib, p.id)}
    ${[[true, 'True in'], [false, 'Not true in'], [null, 'Not worked out for']].map(([value, label]) => group(value).length > 0 && section(label, html`<ul class="lines">${group(value).map(({ c }) => html`<li>${link(lib, c)}${lib.get(c) && html`<p>${prose(lib, lib.get(c).says)}</p>`}</li>`)}</ul>`))}
    ${usedByList(lib, p)}${madeBy(lib, p)}
    ${section('The definition', html`<p>What it means exactly, in the form the checker reads.</p>${lean(p)}`)}` }
}

const caseVerdict = (c) => !['open', 'clear'].includes(c.verdict) ? "Nobody has said whether this one is clear or open." : c.verdict === 'open' ? 'This one is open: it was proved that the library can answer it either way.' : "This one is clear: any idea that gets it wrong is the wrong idea."
function casePage(lib, c) {
  const answers = lib.tablesWith(c.id).flatMap((t) => t.phrases.map((p) => ({ p, value: lib.cell(t, p, c.id) })))
  const proofs = c.proofs.map((id) => lib.get(id)).filter(Boolean)
  return { title: lib.name(c), up: lib.of(c.area, 'area'), map: c.id, body: html`
    ${crumbs([lib.of(c.area, 'area')].filter(Boolean))}
    ${heading(lib.name(c), html`Case <span class="stage">${{ open: 'Open', clear: 'Clear' }[c.verdict] ?? 'No verdict'}</span>`)}
    <p class="lead">${prose(lib, c.says)}</p><p>${caseVerdict(c)}</p>
    ${challengesOn(lib, c.id)}
    ${[[true, 'Ideas true here'], [false, 'Ideas not true here'], [null, 'Not worked out']].map(([value, label]) => { const g = answers.filter((a) => a.value === value); return g.length > 0 && section(label, html`<ul class="lines">${g.map(({ p }) => html`<li>${link(lib, p)}${lib.get(p)?.word && html` <span class="faint">${lib.get(p).word}</span>`}</li>`)}</ul>`) })}
    ${proofs.length > 0 && section('Results about it', lines(lib, proofs))}
    ${usedByList(lib, c)}${madeBy(lib, c)}
    ${section('Exactly', lean(c) || html`<p class="faint">No Lean recorded.</p>`)}` }
}

// Pairs each claim it clashes with to the proof that uses both. Leftover proofs are listed on their own.
function clashes(lib, claim) {
  const proofs = claim.clashProofs.map((id) => lib.of(id, 'result')).filter(Boolean)
  const used = new Set()
  const pairs = claim.clashesWith.map((id) => {
    const why = proofs.filter((r) => r.uses.includes(id) || lib.of(id, 'claim')?.clashProofs.includes(r.id))
    why.forEach((r) => used.add(r.id))
    return { id, why }
  })
  const rest = proofs.filter((r) => !used.has(r.id))
  if (!pairs.length && !rest.length) return ''
  const reason = (r) => html`<p class="why"><b>Because</b> <a href="${href(r)}">${prose(lib, lib.plain(r).text, { links: false })}</a></p>`
  return html`<ul class="clashes">${pairs.map(({ id, why }) => { const other = lib.of(id, 'claim'); return html`<li><p><b>Clashes with</b> ${other ? html`<a href="${href(other)}">${prose(lib, other.says || lib.name(other), { links: false })}</a> ${status(other.status)}` : gone(id)}</p>${why.map(reason)}</li>` })}
    ${rest.map((r) => html`<li>${reason(r)}</li>`)}</ul>`
}
function claimPage(lib, c) {
  const against = clashes(lib, c)
  const fixes = unique(c.clashProofs.flatMap(lib.correctionsBy))
  return { title: lib.name(c), up: lib.of(c.area, 'area'), map: c.id, body: html`
    ${crumbs([lib.of(c.area, 'area')].filter(Boolean))}
    ${heading(lib.name(c), html`Claim ${status(c.status)}`)}
    <p class="lead">${prose(lib, c.says)}</p>
    ${STATUS[c.status] && html`<p>${STATUS[c.status][1]}</p>`}
    ${challengesOn(lib, c.id)}
    ${against && section('What it clashes with', against)}
    ${fixes.length > 0 && section('What changed', fixes.map((f) => correction(lib, f)))}
    ${usedByList(lib, c)}${madeBy(lib, c)}
    ${section('Exactly', lean(c) || html`<p class="faint">No Lean recorded.</p>`)}` }
}

const wordsPage = (lib) => ({ title: 'Words', body: html`${heading('Words')}
  <p class="lead">Everyday words, and the precise ideas behind each.</p>
  ${lib.words.length > 0 && (() => { const none = lib.arguments.filter((a) => !lib.wordsOf(a).length).length; return none > 0 && html`<p><a href="${groupsHref('ideas', { by: 'ideas', key: 'none' })}">${plural(none, 'argument')}</a> of ${lib.arguments.length} use${none === 1 ? 's' : ''} none of these words yet.</p>` })()}
  ${lib.words.length === 0 && html`<p class="faint">No words yet.</p>`}
  ${lib.words.map((word) => section(html`<a href="${href({ kind: 'word', word })}">“${word}”</a>`, html`<ul class="lines">${lib.phrasesFor(word).map((p) => html`<li><a href="${href(p)}">${lib.name(p)}</a></li>`)}</ul>`))}` })

const claimsPage = (lib) => ({ title: 'Claims', body: html`${heading('Claims')}
  <p class="lead">What the library commits to. Each claim is tested against all the others.</p>
  ${lib.claims.length === 0 && html`<p class="faint">No claims yet.</p>`}
  ${['contested', 'open', 'accepted'].map((name) => { const items = lib.claims.filter((c) => c.status === name); return items.length > 0 && section(STATUS[name][0], html`<p class="faint">${STATUS[name][1]}</p>${items.map((c) => html`<article class="claim"><p class="says"><a href="${href(c)}">${prose(lib, c.says || lib.name(c), { links: false })}</a></p>${name === 'contested' && clashes(lib, c)}</article>`)}`) })}
  ${lib.claims.some((c) => !STATUS[c.status]) && section('No status', lines(lib, lib.claims.filter((c) => !STATUS[c.status])))}` })

function correctionsPage(lib) {
  const dates = unique(lib.corrections.map((c) => c.date ?? 'No date')).sort().reverse()
  return { title: 'Corrections', body: html`${heading('Corrections')}
    <p class="lead">What the library got wrong, what replaced it, and which argument showed it. Newest first.</p>
    ${dates.length === 0 && html`<p class="faint">Nothing has been corrected yet.</p>`}
    ${dates.map((date) => section(longDate(date), lib.corrections.filter((c) => (c.date ?? 'No date') === date).map((c) => correction(lib, c))))}` }
}
export const longDate = (date) => {
  const at = new Date(`${date}T12:00:00`)
  return Number.isNaN(at.getTime()) ? date : at.toLocaleDateString('en-US', { day: 'numeric', month: 'long', year: 'numeric' })
}
function challengesPage(lib) {
  const names = unique(['undecided', ...lib.challenges.map((c) => c.outcome)].filter((o) => lib.challenges.some((c) => c.outcome === o)))
  return { title: 'Challenges', body: html`${heading('Challenges')}
    <p class="lead">Objections from fresh readers, and what came of them.</p>
    ${names.length === 0 && html`<p class="faint">Nobody has challenged anything yet.</p>`}
    ${names.map((name) => section(OUTCOMES[name] ?? name, lib.challenges.filter((c) => c.outcome === name).map((c) => challenge(lib, c))))}` }
}

const SEARCH_ORDER = ['argument', 'word', 'area', 'claim', 'phrase', 'case', 'result']
const SEARCH_NAMES = { argument: 'Arguments', word: 'Words', area: 'Areas', claim: 'Claims', phrase: 'Ideas', case: 'Cases', result: 'Results' }
function searchPage(lib, query, { all }) {
  const hits = lib.search(query)
  return { title: query ? `Search: ${query}` : 'Search', search: true, body: html`${heading(query ? html`Search for “${query}”` : 'Search')}
    ${!query ? html`<p class="lead">Type to look through arguments, words, claims, cases and results.</p>` : html`<p class="faint" role="status">${hits.length ? `${hits.length} found` : 'Nothing found. Try fewer or shorter words.'}</p>`}
    ${SEARCH_ORDER.map((kind) => {
      const items = hits.filter((h) => h.item.kind === kind).map((h) => h.item)
      const shown = all ? items : items.slice(0, 8)
      return items.length > 0 && section(SEARCH_NAMES[kind], html`<ul class="lines">${shown.map((item) => html`<li><a href="${href(item)}">${item.kind === 'word' ? `“${item.word}”` : lib.name(item)}</a>${item.kind !== 'word' && html`<p>${prose(lib, item.question || (lib.plain(item).named ? '' : lib.plain(item).text), { links: false })}</p>`}</li>`)}</ul>
        ${items.length > shown.length && html`<p><a href="/search?q=${encodeURIComponent(query)}&all=1">Show all ${items.length}</a></p>`}`)
    })}` }
}

// ---- The map ---------------------------------------------------------------------------------------------------

const MAP_TITLES = {
  here: ['Made here, used elsewhere'], there: ['Made elsewhere, used here'], shared: ['Used here and elsewhere'], clashes: ['Claims others contradict'],
}
function mapPage(lib, item, { all }) {
  if (!item) {
    const linked = lib.arguments.map((a) => {
      const { groups } = neighbourhood(lib, a)
      return { a, n: new Set(Object.values(groups).flat().flatMap((g) => g.arguments.map((x) => x.id))).size }
    }).sort((x, y) => y.n - x.n)
    return { title: 'Map', body: html`${heading('Map')}<p class="lead">Pick an argument to see what connects it to the others. These have the most connections.</p>
      <ul class="lines">${linked.slice(0, all ? undefined : 20).map(({ a, n }) => html`<li><a href="${mapHref(a.id)}">${a.title}</a> <span class="faint">${n ? `connected to ${plural(n, 'argument')}` : 'not connected yet'}</span></li>`)}</ul>
      ${!all && linked.length > 20 && html`<p><a href="/map?all=1">Show all ${linked.length}</a></p>`}` }
  }
  const { groups, direct } = neighbourhood(lib, item)
  const LIMIT = all ? Infinity : 6
  const shownGroups = Object.entries(groups).filter(([, g]) => g.length)
  const things = shownGroups.flatMap(([name, g]) => g.slice(0, LIMIT).map((x) => ({ ...x, name })))
  const weight = new Map()
  for (const { arguments: args } of things) for (const a of args) weight.set(a, (weight.get(a) ?? 0) + 1)
  for (const { argument } of direct) weight.set(argument, 1)
  const ranked = [...weight].sort((x, y) => y[1] - x[1])
  const right = ranked.slice(0, all ? undefined : 14)
  const visible = new Set(right.map(([a]) => a.id))
  const hiddenThings = shownGroups.reduce((n, [, g]) => n + Math.max(0, g.length - LIMIT), 0)
  const hidden = hiddenThings + ranked.length - right.length
  const key = new Map(things.map((t, i) => [t, `t${i}`]))
  const family = item.kind === 'argument' ? [[...(lib.of(item.partOf, 'argument') ? [lib.of(item.partOf, 'argument')] : [])], lib.partsOf(item.id)] : [[], []]
  const box = (a, nodeKey, extra) => html`<div class="spot" data-key="${nodeKey}"><a href="${mapHref(a.id)}" title="${lib.plain(a).text}">${lib.name(a)}</a>${extra}</div>`
  return { title: `Map: ${lib.name(item)}`, up: item, body: html`
    <div class="map-head">${heading(lib.name(item), 'Map')}<p><a href="${href(item)}">Read this ${KIND[item.kind].toLowerCase()}</a></p></div>
    ${family[0].length + family[1].length > 0 && html`<p class="family">${family[0].length > 0 && html`Part of <a href="${mapHref(family[0][0].id)}">${family[0][0].title}</a>. `}${family[1].length > 0 && html`Its parts: ${family[1].map((a, i) => html`${i > 0 && ', '}<a href="${mapHref(a.id)}">${a.title}</a>`)}.`}</p>`}
    ${ranked.length === 0 ? html`<p class="lead">Nothing connects this to another argument yet.</p>` : html`
    <p class="faint">Select anything to put it in the middle.<span class="lines-hint"> Point at something to follow its lines.</span></p>
    <div class="map ${direct.length ? 'direct' : ''}"><svg aria-hidden="true"></svg>
      <div class="col centre"><div class="spot self" data-key="self">${lib.name(item)}</div></div>
      ${!direct.length && html`<div class="col things">${shownGroups.map(([name]) => html`<div class="group g-${name}"><h2>${MAP_TITLES[name]}</h2>${things.filter((t) => t.name === name).map((t) => box(t.thing, key.get(t), html`<span class="faint">${KIND[t.thing.kind].toLowerCase()}<span class="via">, shared with ${t.arguments[0].title}${t.arguments.length > 1 && ` and ${t.arguments.length - 1} more`}</span></span>`))}</div>`)}</div>`}
      <div class="col others"><h2>${direct.length ? 'Arguments that touch it' : 'Other arguments'}</h2>${right.map(([a, n]) => box(a, a.id, html`<span class="faint">${direct.length ? (direct.find((d) => d.argument === a).made ? 'brought it in' : 'uses it') : plural(n, 'link')}</span>`))}</div>
      ${things.map((t) => html`<i hidden data-from="self" data-to="${key.get(t)}" data-group="${t.name}"></i>${t.arguments.filter((a) => visible.has(a.id)).map((a) => html`<i hidden data-from="${key.get(t)}" data-to="${a.id}" data-group="${t.name}"></i>`)}`)}
      ${direct.filter((d) => visible.has(d.argument.id)).map((d) => html`<i hidden data-from="self" data-to="${d.argument.id}" data-group="${d.made ? 'there' : 'here'}"></i>`)}
    </div>
    ${hidden > 0 && html`<p><a href="${mapHref(item.id)}?all=1">Show ${hidden} more</a></p>`}`}` }
}

// ---- Group by ------------------------------------------------------------------------------------------------

// Each way of grouping says, for one argument, which groups it goes in. Only "ideas" can put it in more than one.
const GROUPINGS = [
  { by: 'ideas', name: 'Shared ideas', about: 'the words whose ideas it relies on. One argument can sit under several.',
    keys: (lib, a) => (lib.wordsOf(a).length ? lib.wordsOf(a) : ['none']),
    label: (lib, key) => (key === 'none' ? 'No shared idea yet' : `“${key}”`), order: 'size' },
  { by: 'area', name: 'Area', about: 'the question it was filed under.',
    keys: (lib, a) => [lib.of(a.area, 'area') ? a.area : 'none'],
    label: (lib, key) => (key === 'none' ? 'No area' : lib.get(key).title), order: 'size' },
  { by: 'happened', name: 'What happened', about: 'its most telling step: one that broke an older idea says more than one that followed.',
    keys: (lib, a) => [lib.happened(a) ?? 'none'],
    label: (lib, key) => VERDICTS[key]?.[0] ?? 'No steps yet', order: [...HAPPENED, 'none'] },
  { by: 'ends', name: 'What it ends on', about: 'where most of its digging stopped.',
    keys: (lib, a) => [lib.endsOn(a) ?? 'none'],
    label: (lib, key) => ENDINGS[key]?.[0] ?? 'No endings yet', order: [...ENDS, 'none'] },
  { by: 'depth', name: 'How far down', about: 'how many arguments it sits inside.',
    keys: (lib, a) => [String(lib.ancestors(a).length)],
    label: (lib, key) => (key === '0' ? 'At the top' : `${plural(Number(key), 'level')} down`), order: 'number' },
  { by: 'stage', name: 'How far dug', about: 'whether it has been dug into and attacked.',
    keys: (lib, a) => [STAGES[a.stage] ? a.stage : 'none'],
    label: (lib, key) => STAGES[key]?.[0] ?? 'No stage', order: [...Object.keys(STAGES), 'none'] },
]
const groupsHref = (by, lit) => `/groups?by=${by}${lit ? `&lit=${encodeURIComponent(`${lit.by}:${lit.key}`)}` : ''}`

function grouped(lib, grouping) {
  const groups = new Map()
  for (const a of lib.arguments) for (const key of grouping.keys(lib, a)) {
    if (!groups.has(key)) groups.set(key, [])
    groups.get(key).push(a)
  }
  const list = [...groups].map(([key, items]) => ({ key, items, label: grouping.label(lib, key) }))
  const rank = (g) => (Array.isArray(grouping.order) ? grouping.order.indexOf(g.key) : 0)
  return list.sort((x, y) => (x.key === 'none') - (y.key === 'none')
    || (grouping.order === 'size' ? y.items.length - x.items.length || x.label.localeCompare(y.label)
      : grouping.order === 'number' ? Number(x.key) - Number(y.key) : rank(x) - rank(y)))
}

function groupsPage(lib, url) {
  const grouping = GROUPINGS.find((g) => g.by === url.searchParams.get('by')) ?? GROUPINGS[0]
  // What's lit is kept as the group it came from, so it means the same thing under every grouping.
  const [litBy, ...rest] = (url.searchParams.get('lit') ?? '').split(':')
  const from = GROUPINGS.find((g) => g.by === litBy)
  const lit = from && { by: litBy, key: rest.join(':') }
  const litSet = new Set(lit ? lib.arguments.filter((a) => from.keys(lib, a).includes(lit.key)).map((a) => a.id) : [])
  const following = lit && litSet.size > 0
  const groups = grouped(lib, grouping)
  const total = lib.arguments.length
  const chip = (a) => html`<li><a href="${href(a)}" data-id="${a.id}" class="${litSet.has(a.id) ? 'lit' : ''}">${a.title || lib.name(a)}</a></li>`
  return {
    title: `Grouped by ${grouping.name.toLowerCase()}`, section: 'groups',
    keys: Object.fromEntries(GROUPINGS.map((g, i) => [String(i + 1), groupsHref(g.by, following && lit)])),
    escape: following ? groupsHref(grouping.by) : null,
    body: html`${heading('Group by')}
    <nav class="pivots" aria-label="Group by">${GROUPINGS.map((g, i) => html`<a href="${groupsHref(g.by, following && lit)}" ${g === grouping && raw('aria-current="page"')}><kbd>${i + 1}</kbd> ${g.name}</a>`)}</nav>
    <p class="faint">Grouped by ${grouping.about} Press <kbd>1</kbd>–<kbd>${GROUPINGS.length}</kbd> to regroup. Select a group to follow its arguments when you regroup.</p>
    ${following && html`<p class="following" role="status">Following the ${plural(litSet.size, 'argument')} in <b>${from.label(lib, lit.key)}</b>${from !== grouping && html`, grouped by ${from.name.toLowerCase()}`}. <a href="${groupsHref(grouping.by)}">Stop following</a> <kbd>Esc</kbd></p>`}
    ${grouping.by === 'ideas' && groups.some((g) => g.key === 'none') && html`<p class="faint">${plural(groups.find((g) => g.key === 'none').items.length, 'argument')} of ${total} use${groups.find((g) => g.key === 'none').items.length === 1 ? 's' : ''} no idea that another word stands for. Until they do, nothing ties them into the web.</p>`}
    ${total === 0 ? html`<p class="faint">There are no arguments in the library yet.</p>` : html`<div class="groups">${groups.map((g) => {
      const litHere = g.items.filter((a) => litSet.has(a.id)).length
      // Lit arguments are over-represented here if this group holds at least twice its usual share of them.
      const more = following && litHere >= 3 && litHere / litSet.size >= 2 * (g.items.length / total)
      const mine = lit && lit.by === grouping.by && lit.key === g.key
      return html`<section class="group-box ${mine ? 'source' : ''}">
        <h2><a href="${groupsHref(grouping.by, { by: grouping.by, key: g.key })}" title="Follow these when you regroup">${g.label}</a></h2>
        <p class="count">${plural(g.items.length, 'argument')}${following && html` · <span class="${litHere ? 'lit-count' : ''}">${litHere} followed</span>`}${more && html` <span class="more" title="At least twice its usual share of the arguments you're following">▲ more than usual</span>`}</p>
        ${grouping.by === 'ideas' && g.key !== 'none' && html`<p class="walk-link"><a href="${walkHref(g.key)}">Walk from this idea</a></p>`}
        <ul class="chips">${[...g.items].sort((x, y) => litSet.has(y.id) - litSet.has(x.id)).map(chip)}</ul></section>`
    })}</div>`}` }
}

// ---- Walking from an idea ------------------------------------------------------------------------------------

const walkHref = (word, trail = []) => `/walk/${encodeURIComponent(word)}${trail.map((w, i) => `${i ? '&' : '?'}from=${encodeURIComponent(w)}`).join('')}`

// The words most often used with this one. A word used everywhere counts for less, so one hub can't crowd out the rest.
function neighbours(lib, word) {
  const mine = lib.argumentsFor(word)
  const shared = new Map()
  for (const a of mine) for (const other of lib.wordsOf(a)) if (other !== word) shared.set(other, (shared.get(other) ?? 0) + 1)
  const senses = lib.phrasesFor(word)
  const usesWords = new Set(senses.flatMap((p) => lib.definedWith(p).map((q) => q.word)))
  const usedIn = new Set(lib.phrases.filter((p) => p.word !== word && lib.definedWith(p).some((q) => q.word === word)).map((p) => p.word))
  for (const other of [...usesWords, ...usedIn]) if (other !== word && !shared.has(other)) shared.set(other, 0)
  return [...shared].map(([other, n]) => ({ word: other, n, score: n / Math.sqrt(lib.argumentsFor(other).length || 1), uses: usesWords.has(other), usedIn: usedIn.has(other) }))
    .sort((x, y) => (y.uses || y.usedIn) - (x.uses || x.usedIn) || y.score - x.score || x.word.localeCompare(y.word))
}
// Arguments where something surprising happened come first.
const STAGE_ORDER = ['challenged', 'dug', 'sketched']
const surprising = (lib, args) => [...args].sort((x, y) => HAPPENED.indexOf(lib.happened(x)) - HAPPENED.indexOf(lib.happened(y))
  || STAGE_ORDER.indexOf(x.stage) - STAGE_ORDER.indexOf(y.stage) || String(x.title).localeCompare(String(y.title)))

function walkPage(lib, word, url) {
  const trail = url.searchParams.getAll('from').filter((w) => w !== word && lib.phrasesFor(w).length).slice(-8)
  const senses = lib.phrasesFor(word)
  const near = neighbours(lib, word)
  const args = surprising(lib, lib.argumentsFor(word))
  const all = url.searchParams.has('all')
  const shownArgs = all ? args : args.slice(0, 8)
  const next = [...trail, word]
  return { title: `Walk: “${word}”`, section: 'words', up: { kind: 'word', word }, body: html`
    <nav class="crumbs" aria-label="The way you came"><ol><li><a href="/groups?by=ideas">All ideas</a></li>${trail.map((w, i) => html`<li><a href="${walkHref(w, trail.slice(0, i))}">“${w}”</a></li>`)}<li aria-current="page">“${word}”</li></ol></nav>
    ${heading(`“${word}”`, 'Walking from an idea')}
    <p class="lead">${plural(args.length, 'argument')} rel${args.length === 1 ? 'ies' : 'y'} on ${senses.length === 1 ? 'the idea' : `one of the ${senses.length} ideas`} behind this word. <a href="${href({ kind: 'word', word })}">Read the word’s page</a></p>
    ${section('Next to it', near.length ? html`<p class="faint">The ideas it’s used with most, and the ones it’s defined with. Select one to step to it.</p>
      <ul class="neighbours">${near.map((n) => html`<li><a href="${walkHref(n.word, next)}">“${n.word}”</a>
        <span class="faint">${[n.n > 0 && `${plural(n.n, 'argument')} share${n.n === 1 ? 's' : ''} both`, n.uses && 'defined with it', n.usedIn && 'defined from this'].filter(Boolean).join(' · ')}</span></li>`)}</ul>`
      : html`<p class="faint">Nothing yet. No argument uses this idea alongside another one, and no definition ties it to another word.</p>`)}
    ${section(senses.length === 1 ? 'The idea' : 'Its ideas', html`<ul class="lines">${senses.map((p) => {
      const withOthers = unique(lib.definedWith(p).map((q) => q.word)).filter(Boolean)
      return html`<li><a href="${href(p)}">${lib.name(p)}</a> <span class="faint">${plural(lib.argumentsFor(word).filter((a) => lib.ideasOf(a).includes(p)).length, 'argument')}</span>
        <p>${prose(lib, p.says)}</p>${withOthers.length > 0 && html`<p class="faint">Defined with ${withOthers.map((w, i) => html`${i > 0 && ', '}${w === word ? 'another of its own ideas' : html`<a href="${walkHref(w, next)}">“${w}”</a>`}`)}</p>`}</li>`
    })}</ul>`)}
    ${section('Arguments that use it', args.length ? html`<p class="faint">The most surprising first: where an older idea broke or one word turned out to be two.</p>
      <ul class="lines">${shownArgs.map((a) => html`<li><a href="${href(a)}">${a.title || lib.name(a)}</a> ${verdict(lib.happened(a))}
        ${lib.wordsOf(a).length > 1 && html`<p>Also uses ${lib.wordsOf(a).filter((w) => w !== word).map((w, i) => html`${i > 0 && ', '}<a href="${walkHref(w, next)}">“${w}”</a>`)}</p>`}</li>`)}</ul>
      ${shownArgs.length < args.length && html`<p><a href="${walkHref(word, trail)}${trail.length ? '&' : '?'}all=1">Show all ${args.length}</a></p>`}`
      : html`<p class="faint">No argument uses it yet.</p>`)}` }
}

// ---- Addresses -------------------------------------------------------------------------------------------------

const missing = (what) => ({ title: 'Not found', missing: true, body: html`${heading('Not in the library')}<p class="lead">${what ? html`Nothing here is called <code>${what}</code>. It may have been renamed since the link was made.` : "There's no page at this address."}</p><p><a href="/">Go to all arguments</a></p>` })
const LIST_PAGES = new Map([['words', wordsPage], ['claims', claimsPage], ['corrections', correctionsPage], ['challenges', challengesPage]])
const ITEM_PAGES = { area: areaPage, argument: argumentPage, result: resultPage, phrase: phrasePage, case: casePage, claim: claimPage }

export function render(lib, path, { open = new Set() } = {}) {
  const url = new URL(path, 'http://localhost')
  let parts
  try { parts = url.pathname.split('/').filter(Boolean).map(decodeURIComponent) } catch { parts = ['?'] }
  const [section, id, ...more] = parts
  const all = url.searchParams.has('all')
  const page = (() => {
    if (more.length) return missing()
    if (!section) return homePage(lib)
    if (section === 'search') return searchPage(lib, url.searchParams.get('q')?.trim() ?? '', { all })
    if (section === 'groups' && !id) return groupsPage(lib, url)
    if (section === 'walk') return id && lib.phrasesFor(id).length ? walkPage(lib, id, url) : missing(id)
    if (section === 'map') {
      if (!id) return mapPage(lib, null, { all })
      const item = lib.get(id)
      return item && ['argument', 'phrase', 'case', 'claim', 'result'].includes(item.kind) ? mapPage(lib, item, { all }) : missing(id)
    }
    if (!id) return LIST_PAGES.get(section)?.(lib) ?? missing()
    if (section === 'word') return lib.phrasesFor(id).length ? wordPage(lib, id) : missing(id)
    const item = lib.of(id, section)
    return item && ITEM_PAGES[section] ? ITEM_PAGES[section](lib, item, { open }) : missing(id)
  })()
  return {
    ...page, section: page.section ?? (section === 'word' || section === 'phrase' ? 'words' : section === 'claim' ? 'claims' : section ?? 'home'),
    body: page.body.text, up: page.up ? href(page.up) : section ? '/' : null, map: page.map ? mapHref(page.map) : null,
  }
}

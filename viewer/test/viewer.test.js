import test from 'node:test'
import assert from 'node:assert/strict'
import { existsSync, readFileSync } from 'node:fs'
import { buildLibrary, humanize } from '../web/data.js'
import { openedBody, render } from '../web/views.js'
import { generate } from './generate.mjs'

const real = new URL('../../library.json', import.meta.url)
const BY = ['ideas', 'area', 'happened', 'ends', 'depth', 'stage']
const FIXED = ['/', '/words', '/claims', '/corrections', '/challenges', '/map', '/map?all=1', '/search', '/search?q=free', '/groups', '/groups?by=nope&lit=nope',
  ...BY.map((by) => `/groups?by=${by}`)]
const PAGES = { areas: 'area', phrases: 'phrase', cases: 'case', claims: 'claim', arguments: 'argument', results: 'result' }

// Renders every page and follows every link on it.
function crawl(lib) {
  const paths = [...FIXED, ...lib.words.flatMap((w) => [`/word/${encodeURIComponent(w)}`, `/walk/${encodeURIComponent(w)}`])]
  for (const [key, kind] of Object.entries(PAGES)) for (const item of lib[key]) {
    paths.push(`/${kind}/${encodeURIComponent(item.id)}`)
    if (kind !== 'area') paths.push(`/map/${encodeURIComponent(item.id)}`)
  }
  const links = new Set()
  let slowest = ['', 0]
  for (const path of paths) {
    const start = performance.now()
    const page = render(lib, path)
    const took = performance.now() - start
    if (took > slowest[1]) slowest = [path, took]
    assert.ok(!page.missing, `${path} is missing`)
    assert.doesNotMatch(page.body.replace(/<code>.*?<\/code>/gs, ''), /undefined|\[object Object\]|NaN/, path)
    for (const [, link] of page.body.matchAll(/href="(\/[^"]*)"/g)) links.add(link.replaceAll('&#39;', "'").replaceAll('&amp;', '&'))
  }
  for (const link of links) assert.ok(!render(lib, link).missing, `a link leads nowhere: ${link}`)
  return { pages: paths.length, links: links.size, slowest }
}

test('every page of the real library renders, and no link is dead', { skip: !existsSync(real) }, (t) => {
  t.diagnostic(JSON.stringify(crawl(buildLibrary(JSON.parse(readFileSync(real, 'utf8'))))))
})
test('three hundred made-up arguments', (t) => t.diagnostic(JSON.stringify(crawl(buildLibrary(generate(300))))))
test('every result can be dug to the bottom in place', { skip: !existsSync(real) }, () => {
  const lib = buildLibrary(JSON.parse(readFileSync(real, 'utf8')))
  for (const start of lib.results) {
    const queue = [[start.id, `r>${start.id}`]]
    let steps = 0
    while (queue.length && steps++ < 400) {
      const [id, path] = queue.pop()
      const body = openedBody(lib, { id, path }, new Set())
      assert.ok(body.trim())
      for (const [, next, nextId] of body.matchAll(/data-path="([^"]+)" data-id="([^"]+)"/g)) queue.push([nextId, next.replaceAll('&gt;', '>')])
    }
  }
})
test('empty lists, nulls, loops and ids that lead nowhere', () => {
  crawl(buildLibrary({}))
  const lib = buildLibrary({
    areas: [{ id: 'A', title: 'Area', question: 'Why?', phrases: ['nope'], cases: null, claims: [] }],
    phrases: [{ id: 'P', area: 'nope', word: 'a/b?', says: null, usedBy: ['nope'], madeBy: 'nope' }],
    cases: [{ id: 'C', area: null, verdict: null }],
    claims: [{ id: 'K', status: null, clashesWith: ['nope'], clashProofs: ['nope', 'R'] }],
    arguments: [
      { id: 'X', title: 'X', area: 'A', partOf: 'Y', steps: [{ says: '', verdict: null, by: 'nope', premises: null }, { says: 'No proof', by: null }], source: { url: 'javascript:alert(1)', title: 'bad' }, reuses: ['nope'] },
      { id: 'Y', title: '<script>alert(1)</script>', area: 'A', partOf: 'X' }, { id: 'Z', title: 'Z', area: null, partOf: 'nope' },
    ],
    results: [{ id: 'R', uses: ['S', 'nope'], argument: 'nope' }, { id: 'S', uses: ['R'] }],
    corrections: [{ id: 'c', by: 'nope', brokenBy: null, date: null }],
    challenges: [{ id: 'd', to: 'nope', outcome: 'undecided', says: 'Hm' }, { id: 'e', to: 'X', outcome: 'odd' }],
    tables: [{ id: 'T', phrases: ['P', 'nope'], cases: ['C', 'nope'], cells: [[true]] }],
  })
  crawl(lib)
  const home = render(lib, '/').body
  assert.match(home, /argument\/X/)
  assert.match(home, /argument\/Y/)
  assert.match(home, /argument\/Z/)
  assert.doesNotMatch(home, /<script>/)
  assert.doesNotMatch(render(lib, '/argument/X').body, /javascript:/)
  assert.match(openedBody(lib, { id: 'S', path: 'r>R>S' }, new Set()), /already open above/)
  assert.ok(render(lib, '/argument/%E0%A4%A').missing)
})
test('a result never hides what it assumes', () => {
  const lib = buildLibrary({
    areas: [{ id: 'A', title: 'A', question: '?' }],
    arguments: [{ id: 'X', title: 'X', area: 'A', steps: [
      { says: 'Deep', verdict: 'follows', by: 'R', premises: [{ id: '1', kind: 'fact', says: 'Power grows.' }, { id: '2', kind: 'other', says: 'm ≠ []' }] },
      { says: 'Top', verdict: 'follows', by: 'T', premises: [] },
    ] }],
    results: [{ id: 'R', uses: [] }, { id: 'T', uses: ['R'] }],
    challenges: [{ id: 'c', to: 'A', says: 'About the area', outcome: 'undecided' }],
  })
  const inside = openedBody(lib, { id: 'R', path: 's1>T>R' }, new Set())
  for (const body of [inside, render(lib, '/result/R').body]) {
    assert.match(body, /Power grows/)
    assert.match(body, /1 thing nobody has put into plain English/)
    assert.match(body, /only the 2 assumptions above/)
  }
  assert.match(openedBody(lib, { path: 's0', argument: 'X', step: '0' }, new Set()), /1 thing nobody has put/)
  assert.match(render(lib, '/area/A').body, /About the area/)
})
test('what nobody has worked out is not shown as an answer', () => {
  const lib = buildLibrary({
    phrases: ['P', 'Q'].map((id) => ({ id, word: 'w', says: id })), cases: [{ id: 'C', verdict: null, says: 'c' }],
    tables: [{ id: 'T', phrases: ['P', 'Q'], cases: ['C'], cells: [[true, 1], [null]] }],
  })
  assert.doesNotMatch(render(lib, '/word/w').body, /class="same"|same answer|No case here/)
  assert.match(render(lib, '/case/C').body, /No verdict/)
})
test('odd addresses are just not found', () => {
  const lib = buildLibrary({})
  for (const path of ['/constructor', '/toString', '/__proto__', '/constructor/x', '/nope']) assert.ok(render(lib, path).missing, path)
})
test('names', () => {
  assert.equal(humanize('Schools.high_spending_isnt_enough'), "High spending isn't enough")
  assert.equal(humanize('Phrases.NobodyCouldInterfere'), 'Nobody could interfere')
  assert.equal(humanize('Schools.record'), 'Schools')
})
test('regrouping keeps the same arguments lit, and walking keeps the way back', () => {
  const lib = buildLibrary({
    areas: [{ id: 'A', title: 'Area A', question: '?' }, { id: 'B', title: 'Area B', question: '?' }],
    phrases: [
      { id: 'P.Free', word: 'free, or not', says: 'free', lean: 'def Free := True', usedBy: ['X', 'Y'] },
      { id: 'P.Just', word: 'just', says: 'just', lean: 'def Just := Free ∧ True', usedBy: ['Y'] },
    ],
    arguments: [
      { id: 'X', title: 'Ex', area: 'A', steps: [{ says: 's', verdict: 'breaks', by: null }] },
      { id: 'Y', title: 'Why', area: 'B', partOf: 'X', steps: [{ says: 's', verdict: 'follows', by: null }] },
      { id: 'Z', title: 'Zed', area: 'B', steps: [] },
    ],
  })
  assert.deepEqual(lib.wordsOf(lib.get('Y')), ['free, or not', 'just'])
  assert.deepEqual(lib.definedWith(lib.get('P.Just')).map((p) => p.id), ['P.Free'])
  const lit = (body) => [...body.matchAll(/data-id="([^"]+)" class="lit"/g)].map((m) => m[1]).sort()
  // Follow area B, then regroup by ideas: the same two arguments stay lit, each wherever it lands.
  const byArea = render(lib, '/groups?by=area&lit=area%3AB')
  assert.deepEqual(lit(byArea.body), ['Y', 'Z'])
  const byIdeas = render(lib, byArea.keys['1'])
  assert.equal(new URL(byArea.keys['1'], 'http://x').searchParams.get('lit'), 'area:B')
  assert.deepEqual([...new Set(lit(byIdeas.body))], ['Y', 'Z'])
  assert.match(byIdeas.body, /No shared idea yet/)
  assert.match(byIdeas.body, /1 argument of 3 uses no idea/)
  assert.equal(byIdeas.escape, '/groups?by=ideas')
  assert.equal(render(lib, '/groups?by=area').escape, null)
  // A word with a comma in it survives the trail.
  const walk = render(lib, '/walk/just?from=free%2C%20or%20not')
  assert.match(walk.body, /href="\/walk\/free%2C%20or%20not">“free, or not”<\/a><\/li><li aria-current/)
  assert.match(walk.body, /defined with it/)
  assert.match(render(lib, '/walk/free%2C%20or%20not').body, /defined from this/)
  assert.ok(render(lib, '/walk/nope').missing)
})

// Turns library.json into something the pages can ask questions of.
// The file may have empty lists, nulls and ids that lead nowhere, so nothing here trusts a reference.

const list = (value) => (Array.isArray(value) ? value.filter((v) => v !== null && v !== undefined) : [])
const KINDS = {
  areas: 'area', phrases: 'phrase', cases: 'case', claims: 'claim', arguments: 'argument', results: 'result',
  corrections: 'correction', challenges: 'challenge', tables: 'table',
}
const LISTS = {
  areas: ['knobs', 'phrases', 'cases', 'claims'], phrases: ['usedBy'], cases: ['proofs'], claims: ['clashesWith', 'clashProofs'],
  arguments: ['steps', 'endings', 'reuses', 'adds'], results: ['uses', 'usedBy'], corrections: [], challenges: [],
  tables: ['phrases', 'cases', 'cells'],
}

const unique = (items) => [...new Set(items)]
// Most telling first: a step that broke an older idea says more about an argument than one that followed.
export const HAPPENED = ['breaks', 'splits', 'fails', 'open', 'follows']
export const ENDS = ['value', 'fact', 'meaning', 'model', 'proved']

// `Schools.falling_short_isnt_enough` -> "Falling short isn't enough"
export function humanize(id) {
  const parts = String(id ?? '').split('.')
  let name = parts.pop()
  if (/^record$/i.test(name) && parts.length) name = parts.pop()
  name = name.replace(/Record$/, '')
  const words = name
    .replace(/_/g, ' ')
    .replace(/([a-z0-9])([A-Z])/g, '$1 $2')
    .replace(/([A-Z])([A-Z][a-z])/g, '$1 $2')
    .toLowerCase()
    .replace(/\b(isn|aren|doesn|don|won|can|couldn|wouldn|didn|wasn)t\b/g, "$1't")
    .trim()
  return words ? words[0].toUpperCase() + words.slice(1) : String(id ?? '')
}

const push = (map, key, value) => {
  if (key === null || key === undefined) return
  const at = map.get(key)
  if (at) { if (!at.includes(value)) at.push(value) } else map.set(key, [value])
}

export function buildLibrary(file) {
  const lib = { generated: file?.generated ?? null }
  const byId = new Map()
  for (const [key, kind] of Object.entries(KINDS)) {
    lib[key] = list(file?.[key]).filter((item) => item.id).map((item) => {
      const copy = { ...item, kind }
      for (const name of LISTS[key]) copy[name] = list(item[name])
      return copy
    })
    for (const item of lib[key]) if (!byId.has(item.id)) byId.set(item.id, item)
  }
  for (const argument of lib.arguments) {
    argument.steps = argument.steps.map((step) => ({ ...step, premises: list(step.premises) }))
  }
  lib.get = (id) => byId.get(id) ?? null
  lib.of = (id, kind) => { const item = byId.get(id); return item?.kind === kind ? item : null }

  // Steps say what their result shows in plain English, and small results often don't say it themselves.
  const stepsBy = new Map()
  for (const argument of lib.arguments) argument.steps.forEach((step, index) => push(stepsBy, step.by, { argument, step, index }))
  lib.stepsBy = (id) => stepsBy.get(id) ?? []

  const index = (items, key) => {
    const map = new Map()
    for (const item of items) push(map, item[key], item)
    return (id) => map.get(id) ?? []
  }
  lib.challengesTo = index(lib.challenges, 'to')
  lib.correctionsFrom = index(lib.corrections, 'brokenBy')
  lib.correctionsBy = index(lib.corrections, 'by')
  lib.resultsIn = index(lib.results, 'argument')
  lib.phrasesFor = index(lib.phrases, 'word')
  lib.words = [...new Set(lib.phrases.map((p) => p.word).filter(Boolean))].sort((a, b) => a.localeCompare(b))

  // Nesting. A parent that isn't there, or a loop, must not hide an argument.
  const children = new Map()
  for (const a of lib.arguments) if (a.partOf !== a.id && lib.of(a.partOf, 'argument')) push(children, a.partOf, a)
  lib.partsOf = (id) => children.get(id) ?? []
  lib.ancestors = (argument) => {
    const chain = []
    const seen = new Set([argument.id])
    let up = lib.of(argument.partOf, 'argument')
    while (up && !seen.has(up.id)) { chain.unshift(up); seen.add(up.id); up = lib.of(up.partOf, 'argument') }
    return chain
  }
  // The arguments to list first in an area: the ones whose parent isn't in the same area.
  lib.rootsIn = (area) => {
    const here = lib.arguments.filter((a) => a.area === area)
    const roots = here.filter((a) => lib.of(a.partOf, 'argument')?.area !== area || a.partOf === a.id)
    const reached = new Set()
    const reach = (a) => {
      if (reached.has(a.id)) return
      reached.add(a.id)
      lib.partsOf(a.id).forEach(reach)
    }
    roots.forEach(reach)
    for (const a of here) if (!reached.has(a.id)) { roots.push(a); reach(a) }
    return roots
  }
  lib.homeless = lib.arguments.filter((a) => !lib.of(a.area, 'area'))

  // Who made each shared thing, and which arguments use it.
  const users = new Map()
  for (const r of lib.results) if (r.argument) for (const id of r.uses) push(users, id, r.argument)
  for (const a of lib.arguments) for (const id of a.reuses) push(users, id, a.id)
  for (const p of lib.phrases) for (const id of p.usedBy) push(users, p.id, id)
  lib.madeBy = (item) => lib.of(item?.kind === 'result' ? item.argument : item?.madeBy, 'argument')
  lib.usersOf = (id) => (users.get(id) ?? []).map((a) => lib.of(a, 'argument')).filter(Boolean)

  // The ideas behind each word that an argument relies on, however far down: through its results,
  // what they use in turn, and the phrases that say they're used by it.
  const ideasOf = new Map()
  lib.ideasOf = (argument) => {
    if (ideasOf.has(argument.id)) return ideasOf.get(argument.id)
    const seen = new Set()
    const queue = [...argument.reuses, ...argument.adds, ...argument.steps.map((s) => s.by), ...lib.resultsIn(argument.id).map((r) => r.id)]
    while (queue.length) {
      const id = queue.pop()
      if (!id || seen.has(id)) continue
      seen.add(id)
      const thing = lib.get(id)
      if (thing?.kind === 'result') queue.push(...thing.uses)
    }
    for (const p of lib.phrases) if (p.usedBy.includes(argument.id)) seen.add(p.id)
    const found = lib.phrases.filter((p) => p.word && seen.has(p.id))
    ideasOf.set(argument.id, found)
    return found
  }
  lib.wordsOf = (argument) => unique(lib.ideasOf(argument).map((p) => p.word)).sort((a, b) => a.localeCompare(b))
  const byWord = new Map()
  for (const a of lib.arguments) for (const word of lib.wordsOf(a)) push(byWord, word, a)
  lib.argumentsFor = (word) => byWord.get(word) ?? []

  // Which other ideas a definition is written with: other phrases named in its Lean.
  const named = new Map(lib.phrases.map((p) => [p, new RegExp(`(?<![\\w'])${p.id.split('.').pop().replace(/[^\w]/g, '\\$&')}(?![\\w'])`)]))
  lib.definedWith = (phrase) => lib.phrases.filter((q) => q !== phrase && q.word && named.get(q).test(phrase.lean ?? ''))

  // What happened in an argument, by its most telling step, and where its digging mostly stopped.
  lib.happened = (argument) => HAPPENED.find((v) => argument.steps.some((s) => s.verdict === v)) ?? (argument.steps.length ? 'follows' : null)
  lib.endsOn = (argument) => {
    const counts = new Map()
    for (const e of argument.endings) if (e.kind) counts.set(e.kind, (counts.get(e.kind) ?? 0) + 1)
    return [...counts].sort((a, b) => b[1] - a[1] || ENDS.indexOf(a[0]) - ENDS.indexOf(b[0]))[0]?.[0] ?? null
  }

  // Challenges to an argument, or to anything it proved or brought in.
  lib.challengesAround = (argument) => {
    const ids = new Set([argument.id, ...argument.adds, ...argument.steps.map((s) => s.by), ...lib.resultsIn(argument.id).map((r) => r.id)])
    return [...ids].flatMap(lib.challengesTo)
  }

  // A name in backticks may be a whole id or only its last part. Link it if there's just one it could be.
  const short = new Map()
  for (const id of byId.keys()) push(short, id.split('.').pop(), id)
  lib.resolve = (name) => {
    if (byId.has(name)) return name
    const found = short.get(name.split('.').pop())?.filter((id) => id === name || id.endsWith(`.${name}`)) ?? []
    return found.length === 1 ? found[0] : null
  }

  // What each idea says about each case, from the tables.
  lib.tablesWith = (id) => lib.tables.filter((t) => t.phrases.includes(id) || t.cases.includes(id))
  lib.cell = (table, phrase, kase) => {
    const value = table.cells[table.phrases.indexOf(phrase)]?.[table.cases.indexOf(kase)]
    return typeof value === 'boolean' ? value : null
  }
  lib.differences = (table, a, b) => table.cases.filter((c) => {
    const [x, y] = [lib.cell(table, a, c), lib.cell(table, b, c)]
    return x !== null && y !== null && x !== y
  })

  lib.name = (item) => {
    if (!item) return ''
    if (item.title) return item.title
    return humanize(item.id)
  }
  // The plain-English text for anything, and whether we had to fall back to its name.
  lib.plain = (item) => {
    const said = item.says || (item.kind === 'result' && lib.stepsBy(item.id).find((s) => s.step.says)?.step.says)
    return said ? { text: said, named: false } : { text: lib.name(item), named: true }
  }

  let searchable = null
  lib.search = (query) => {
    const tokens = query.toLowerCase().split(/\s+/).filter(Boolean)
    if (!tokens.length) return []
    searchable ??= [
      ...lib.words.map((word) => ({ item: { kind: 'word', id: word, word }, head: word.toLowerCase(), body: '' })),
      ...[...lib.arguments, ...lib.areas, ...lib.claims, ...lib.phrases, ...lib.cases, ...lib.results].map((item) => ({
        item,
        head: lib.name(item).toLowerCase(),
        body: [item.id, item.says, item.question, item.word, item.opponent, item.source?.author, item.source?.title,
          ...(item.kind === 'argument' ? item.steps.map((s) => s.says) : []),
          item.kind === 'result' && !item.says ? lib.plain(item).text : ''].filter(Boolean).join(' ').toLowerCase(),
      })),
    ]
    const found = []
    for (const { item, head, body } of searchable) {
      let score = 0
      for (const token of tokens) {
        const at = head.indexOf(token)
        const part = at === 0 ? 8 : at > 0 ? (/[\s"“(]/.test(head[at - 1]) ? 6 : 3) : body.includes(token) ? 1 : 0
        if (!part) { score = 0; break }
        score += part
      }
      if (score) found.push({ item, score: score + (head === query.toLowerCase().trim() ? 10 : 0) })
    }
    return found.sort((a, b) => b.score - a.score)
  }
  return lib
}

// The things that connect one item to other arguments, for the map.
export function neighbourhood(lib, item) {
  const groups = { here: [], there: [], shared: [], clashes: [] }
  if (item.kind !== 'argument') {
    const owner = lib.madeBy(item)
    const args = [...new Set([owner, ...lib.usersOf(item.id)])].filter(Boolean)
    return { groups, direct: args.map((a) => ({ argument: a, made: a === owner })) }
  }
  const mine = new Set([...item.adds, ...lib.resultsIn(item.id).map((r) => r.id)])
  const used = new Set([...item.reuses, ...lib.resultsIn(item.id).flatMap((r) => r.uses)])
  for (const p of lib.phrases) if (p.usedBy.includes(item.id)) used.add(p.id)
  for (const id of new Set([...mine, ...used])) {
    const thing = lib.get(id)
    if (!thing || !['phrase', 'case', 'claim', 'result'].includes(thing.kind)) continue
    const owner = lib.madeBy(thing)
    const others = lib.usersOf(id).filter((a) => a !== item)
    if (owner === item || (!owner && mine.has(id))) {
      if (others.length) groups.here.push({ thing, arguments: others })
    } else if (owner) groups.there.push({ thing, arguments: [owner] })
    else if (others.length) groups.shared.push({ thing, arguments: others })
    if (thing.kind === 'claim' && owner === item) {
      const against = [...new Set(thing.clashesWith.map((c) => lib.madeBy(lib.of(c, 'claim'))))].filter((a) => a && a !== item)
      if (against.length) groups.clashes.push({ thing, arguments: against })
    }
  }
  for (const group of Object.values(groups)) group.sort((a, b) => b.arguments.length - a.arguments.length)
  return { groups, direct: [] }
}

// Writes a big made-up library in the shape of docs/library-format.md, to try the viewer at size.
//   node viewer/test/generate.mjs out.json [arguments]
import { writeFileSync } from 'node:fs'

let seed = 7
const random = () => ((seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648)
const int = (n) => Math.floor(random() * n)
const pick = (from) => from[int(from.length)]
const some = (from, n) => [...new Set(Array.from({ length: n }, () => pick(from)))].filter(Boolean)
const NOUNS = 'trust,privacy,wages,borders,schools,juries,rent,speech,consent,merit,duty,debt,housing,police,taxes,voting,markets,parents,courts,forests'.split(',')
const sentence = () => `${pick(['More', 'Less', 'Fairer', 'Private', 'Public'])} ${pick(NOUNS)} ${pick(["doesn't settle", 'depends on', 'comes before', 'can undo'])} ${pick(NOUNS)}${pick([', even when nobody objects.', '.', ', unless most people would give it up.'])}`

export function generate(count = 300) {
  const areas = [], phrases = [], cases = [], claims = [], args = [], results = [], corrections = [], challenges = [], tables = []
  const file = 'Arguments/Made/Up.lean'
  const date = () => `2026-${String(1 + int(12)).padStart(2, '0')}-${String(1 + int(28)).padStart(2, '0')}`
  for (let i = 0; i < 12; i++) areas.push({ id: `Areas.area${i}`, title: `About ${NOUNS[i]}`, question: `What do we owe each other over ${NOUNS[i]}?`, world: null, knobs: [{ name: 'k', says: sentence() }], phrases: [], cases: [], claims: [] })
  const shared = (list, key, n, make) => { for (let i = 0; i < n; i++) { const area = pick(areas); const item = { area: area.id, says: sentence(), lean: 'def X : Prop := True', file, line: i, madeBy: null, ...make(i) }; list.push(item); area[key].push(item.id) } }
  shared(phrases, 'phrases', 160, (i) => ({ id: `Phrases.IdeaNumber${i}`, word: NOUNS[i % 20], usedBy: [] }))
  shared(cases, 'cases', 120, (i) => ({ id: `Cases.situation${i}`, verdict: pick(['clear', 'open']), proofs: [] }))
  shared(claims, 'claims', 150, (i) => ({ id: `Claims.Claim${i}`, status: pick(['accepted', 'accepted', 'contested', 'open']), clashesWith: [], clashProofs: [] }))
  const things = [...phrases, ...cases, ...claims]
  for (let i = 0; i < count; i++) {
    const id = `Made.Argument${i}.record`
    const own = Array.from({ length: 6 + int(9) }, (_, n) => ({
      id: `Made.Argument${i}.result_${n}`, says: random() < 0.65 ? sentence() : '', lean: `theorem result_${n} (h : p → q) : ${'q ∧ '.repeat(int(20))}p`,
      file, line: n, argument: id, uses: some(random() < 0.8 ? [...things, ...results.slice(-60)] : results, int(8)).map((x) => x.id), usedBy: [],
    }))
    own.forEach((r, n) => { if (n && random() < 0.7) r.uses.push(own[int(n)].id) })
    results.push(...own)
    args.push({
      id, title: `${sentence().slice(0, -1)} (${i})`, area: pick(areas).id, partOf: i > 20 && random() < 0.6 ? args[int(i)].id : null,
      source: random() < 0.5 ? { author: 'A. Writer', title: 'An essay', date: '2020', url: null } : null, question: `Does ${pick(NOUNS)} matter?`, says: sentence(),
      steps: own.slice(0, 5).map((r) => ({ says: sentence(), verdict: pick(['follows', 'fails', 'splits', 'breaks', 'open']), by: r.id, premises: Array.from({ length: int(4) }, (_, n) => ({ id: `${r.id}#${n}`, kind: pick(['fact', 'value', 'meaning', 'other']), says: sentence(), used: random() < 0.8 })) })),
      opponent: sentence(), endings: [{ kind: pick(['proved', 'fact', 'value', 'meaning', 'model']), says: sentence() }], stage: pick(['sketched', 'dug', 'challenged']),
      score: { reused: 0, added: 0, corrected: 0 }, reuses: some(things, 5).map((x) => x.id), adds: [], file, line: 1,
    })
  }
  const byId = new Map([...results].map((r) => [r.id, r]))
  for (const r of results) { r.uses = [...new Set(r.uses)].filter((u) => u !== r.id); for (const u of r.uses) byId.get(u)?.usedBy.push(r.id) }
  for (const a of args) for (const id of a.reuses) phrases.find((p) => p.id === id)?.usedBy.push(a.id)
  for (const thing of things) if (random() < 0.7) { const a = pick(args); thing.madeBy = a.id; a.adds.push(thing.id) }
  for (const c of claims) if (c.status === 'contested') { const other = pick(claims); const proof = pick(results); if (other !== c) { c.clashesWith.push(other.id); other.clashesWith.push(c.id); c.clashProofs.push(proof.id); other.clashProofs.push(proof.id) } }
  for (let i = 0; i < 80; i++) corrections.push({ id: `Corrections.c${i}`, date: date(), was: sentence(), now: sentence(), brokenBy: pick(args).id, by: pick(results).id })
  for (let i = 0; i < 120; i++) challenges.push({ id: `Challenges.c${i}`, to: pick([...args, ...things, ...results]).id, date: date(), says: sentence(), outcome: pick(['upheld', 'rejected', 'undecided']), reply: random() < 0.7 ? sentence() : '' })
  for (const area of areas) tables.push({ id: `${area.id}.table`, area: area.id, phrases: area.phrases, cases: area.cases, cells: area.phrases.map(() => area.cases.map(() => pick([true, false, null]))) })
  return { generated: '2026-12-21T12:00:00', areas, phrases, cases, claims, arguments: args, results, corrections, challenges, tables }
}
if (process.argv[1]?.endsWith('generate.mjs') && process.argv[2]) writeFileSync(process.argv[2], JSON.stringify(generate(Number(process.argv[3] ?? 300))))

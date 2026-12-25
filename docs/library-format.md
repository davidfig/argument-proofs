# library.json

Everything in the library, written by Lean from the checked proofs. `scripts/watch.sh` rewrites it after every change that builds. Read it; never edit it. If it isn't there, run `scripts/library check`. `python3 scripts/test_checks.py` checks that every id in it leads somewhere.

All `id`s are full Lean names (`Watching.nothing_to_hide`), unique across the file, and every reference is an id. `file` is relative to the repo root and `line` is 1-based. `says` is always plain English for a human; `lean` is the source or statement.

| Key | What it holds |
| --- | --- |
| `generated` | When it was written (ISO time) |
| `areas` | `{id, title, question, world, knobs[], phrases[], cases[], claims[]}`. An area is one subject with its own small world (power, standing, voting, evidence). `world` is null if it has none. `knobs` are the open questions left adjustable: `{name, says}`, from the old `Knobs` structure or from `@[knob]` declarations in the area |
| `phrases` | `{id, area, word, says, lean, file, line, usedBy[], madeBy}`. A shared idea. `word` is the everyday word it sits behind ("free"), so several phrases share one word. `usedBy` lists argument ids. `madeBy` is the argument that brought it in, or null. `type` is its Lean type, and `builtFrom` the library's own definitions it's made of |
| `cases` | `{id, area, verdict, says, lean, file, line, proofs[], madeBy}`. A concrete situation everything is tested on. `verdict` is `clear` or `open`; an open case is proved to be answerable both ways |
| `claims` | `{id, area, status, says, lean, file, line, clashesWith[], clashProofs[], madeBy}`. `status` is `accepted` (proved to hold with all the others, however the open questions are settled), `contested` (proved to clash) or `open` (proved answerable both ways) |
| `arguments` | See below |
| `results` | `{id, says, lean, file, line, argument, uses[], usedBy[]}`. Every theorem. `uses` and `usedBy` hold ids of results, phrases, cases and claims, which is the dependency graph. `says` is often empty for small helper theorems; an argument's steps say the important ones in plain English. `argument` is null for results in `Areas/` |
| `corrections` | `{id, date, was, now, brokenBy, by}`. What the library got wrong and what showed it. `brokenBy` is an argument id, `by` a result id |
| `challenges` | `{id, to, date, says, outcome, reply}`. Objections. `to` is the id of anything in the file. `outcome` is `upheld`, `rejected` or `undecided` (waiting for a person) |
| `tables` | `{id, area, phrases[], cases[], cells[][]}`. `cells[p][c]` is true, false or null (not worked out): does phrase `p` hold in case `c`? |
| `standIns` | `{id, field, says, word, lean, file, line}`. A yes-or-no property a structure takes as given instead of defining: `id` is the structure, `field` the property. `word` is the phrase word its name matches, or null. Matches are the to-do list for defining things |

## Arguments

`{id, title, area, partOf, source, question, says, steps[], opponent, endings[], stage, score, reuses[], adds[], file, line}`

- `partOf`: the parent argument's id, or null. Arguments nest, so a reader can go from an essay down to one of its premises.
- `source`: `{author, title, date, url}` or null. `url` can be null.
- `question`: what it's about. `says`: the argument in a sentence or two.
- `steps[]`: `{says, verdict, by, premises[]}`. `verdict` is one of `follows`, `fails`, `splits` (one word, two ideas), `breaks` (it broke something older), `open`. `by` is a result id. `premises` are `{id, kind, says, used}` where `kind` is `fact`, `value`, `meaning` or `other`. A premise's `id` is a label, not a reference. When a comment didn't explain a premise, `says` is its Lean name or statement.
- `opponent`: the best reply to it, in plain English.
- `endings[]`: `{kind, says}`. Where the digging stopped: `proved`, `fact` (go and check), `value`, `meaning`, `model` (the model can't say it yet).
- `stage`: `sketched`, `dug` or `challenged`.
- `reuses[]`, `adds[]`: ids of the shared things and other arguments' results it uses, and of the phrases, cases and claims it brought in.
- `score`: `{reused, added, corrected}`: how many of each, and how many corrections it caused.

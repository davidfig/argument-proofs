# argument-proofs

A library of arguments written in [Lean](https://lean-lang.org). Each one is taken apart until every word in it is defined, tried on concrete cases, and connected to the others, so a new argument can show that an older one was wrong.

The point is the defining. Lean's part is to make sure nothing is skipped, and to notice when a change here breaks something there.

```bash
scripts/library --help     # read it, challenge it, add to it
scripts/watch.sh           # keeps the proofs running: rebuilds on every change and says what broke
scripts/library check      # one check of everything, which also rewrites library.json
python3 scripts/test_checks.py   # breaks a copy on purpose, to make sure the checks catch it
```

## How it's built

**Cases are at the center.** `Areas/<area>/` holds concrete situations. Nearly everyone judges a `@[clear_case]` the same way. People disagree about an `@[open_case]`. Every phrase and claim is tried on them, so one new case re-tests everything older.

**Phrases, not words.** If a word can mean two things, it's the wrong word. `@[phrase "free"] NobodyCouldInterfere` is one idea, and "free" is only the signpost to it. Using one name for two things in two files is an error. So is a phrase behind a word that no case tells apart from the word's other phrases of the same type, and two phrases written exactly the same way. Each table row has to be worked out from its own phrase: computed from it, proved about it, or vouched for by a theorem that names it (`matching`). The check only sees that the phrase is used, so a row that calls the phrase and then ignores the answer would still pass. Phrases of different types behind one word aren't compared, and are listed instead; a definition written differently but meaning the same (the two sides of an "or" swapped) isn't caught. Phrases that give the same answer in every case are reported, and `scripts/library duplicates` lists pairs that look like one idea under two names: same answers, same parts, similar descriptions.

**Stand-ins.** An argument can take a yes-or-no property as given, like a `World` field `large : Regime → Prop`, instead of defining it. Each such field is a word the library hasn't pinned down. Every check lists the ones whose name matches a word that already has phrases, as a to-do, and counts the rest; `scripts/library standins` lists them all. They don't fail the build: replace a stand-in with a phrase when you dig into that argument.

**Areas, each with its own small world.** Power over others, being treated as an equal, votes, evidence, forms of government. Where they meet is in `Areas/Bridges.lean`.

**Claims have to hold together.** Each thing in dispute ("who can object to having no say", "when is what you hear a reason") is a small structure of its own, and the library's answer to it is a `@[meaning]`. An argument states what it commits to as a `@[claim]` about one or more of these, and proves it of the library's meaning. If a new one doesn't fit, either the world changes, which re-tests every older claim, or there's a proof that two of them clash (`@[clash]`) and one is marked `@[contested]` and kept.

**Open questions have to stay open.** Each one the meaning leaves unsettled is a `@[knob]`, declared in the file that needs it (`Core/Settings.lean`). Every claim has to hold however every question is settled, including ones nobody has asked yet, and each `@[open_question]` needs a setting that says yes and one that says no. So a claim that quietly settles one breaks the build, and adding a question can't break anyone else's proof.

**Many agents at once.** A new disputed idea, with its claims and open questions, goes in a file of its own, and nothing shared has to be edited: `scripts/imports` writes the import list in `Arguments.lean` before every build. The governing and evidence areas work this way. Power and standing still use the older design, one `World` and one `Knobs` for the whole area, which the checker also accepts.

**Every argument has a record** (`@[argument]`): its question, its steps and what each showed, the best reply to it, where the digging stopped, and how far it's been taken. Arguments nest, so you can go from an essay down to one of its premises.

**Mistakes are kept.** `Corrections.lean` says what the library used to hold, what replaced it, and which argument showed it. `Challenges.lean` holds objections and what came of them.

`#check_library` enforces all of this on every build. The rules are in `Core/Check.lean`.

### What it can't notice

- **Claims that are wrong together.** A clash shows that two claims can't both be held, not which is wrong, and no clash doesn't mean they're right. The school plan's critic was dismissed by two claims that fit together perfectly.
- **An unfair translation,** or a clear case that isn't clear. That's what the fresh reader is for (`docs/challenging.md`).
- **Shallow digging.** It can tell that the opponent's reply is missing, not that it's weak.

## Where things are

| | |
| --- | --- |
| `Arguments/Areas/` | The shared part. In governing, one folder per thing in dispute (`Rule/`, `Escape/`, `Say/`, `Vote/`), each with `Phrases.lean` (definitions and cases) and `Claims.lean` (claims, open questions, the library's meaning and its proofs). Evidence is laid out the same way: `Reason/`, `Enough/`, and `Weight/` for how much a second voice adds |
| `Arguments/Freedom/` | What is it to be free, to want something, for something to be yours |
| `Arguments/Government/` | Madison (`Federalist10/`), `Brutus/`, and the wider debate (`Ratification/`) |
| `Arguments/Believing/` | When is someone's word a reason to believe it? |
| `Arguments/Watching/`, `Schools/`, `Voting/` | Being watched, a school plan, Condorcet's paradox |
| `Arguments/Core/` | The tools: tags, records, checks, export, and `#premises`, `#readings`, `#quotes` and `#weigh` for reading one argument |
| `library.json` | Everything, for viewers and programs. Written by the build; the form is in `docs/library-format.md` |
| `sources/` | Texts the arguments translate. `federalist10.txt` is from the [Avalon Project](https://avalon.law.yale.edu/18th_century/fed10.asp) |

`scripts/library list` shows every argument.

## Adding an argument

1. `scripts/library new Work/OpenOffices --area power --title "Open offices"` starts the file.
2. Take it apart, following `docs/digging.md`.
3. `scripts/library try <file>` says what it would break, without changing anything.
4. `scripts/library packet <id>` gives a fresh reader what they need to challenge it. Record what they find with `scripts/library challenge`, and settle it with `scripts/library decide`. A disagreement about a clear case goes to a person.

If the argument has a source text, put the translation inside the proof: save the text in `sources/`, quote each passage in the comment on the definition that translates it, and let `#quotes` check the wording. `Federalist10/Simple.lean` and `LargeRepublic.lean` show how, with a `Reading` for each way of taking the disputed words.

## What Lean can do for an argument

| It can | Example |
| --- | --- |
| **Confirm a step:** the conclusion follows from the premises | `Simple.charitable_follows` |
| **Falsify a step:** a counterexample where the premises hold and the conclusion fails | `Simple.literal_fails`, `DegreesOfLiberty.degrees_break_it` |
| **Falsify a position:** its premises can't all be true | `Conflict.cannot_hold_all_four` |
| **Falsify a demand:** nothing could meet it | `Condorcet.no_rule_always_satisfies_the_majority` |
| **List what a conclusion rests on,** and what it doesn't use | `#premises` |
| **Break a premise into smaller ones,** and check that the pieces really add up to it | `Detailed.two_ways_to_remove`, `Detailed.destroying_liberty_unacceptable` |
| **Show a premise is needed:** drop it and the conclusion can fail | `Whole.need_people_must_rule` and the other `need_` theorems |
| **Show a claim is empty:** true by definition, so not worth arguing about | `Detailed.two_cures` |
| **Find the gap** between what was proved and what was wanted | `Whole.nothing_may_be_acceptable`, `Simple.charitable_is_weaker` |
| **Compare readings:** which meanings of the words the argument survives | `#readings Simple.Follows`, `#readings LargeRepublic.Follows` |
| **Weigh a conclusion:** how strongly it's supported, by the weakest link, what caps it and what would raise it; separate routes combine | `#weigh Brutus.by_representation, Brutus.by_diversity, …` |
| **Show a reading changes what's needed** | `LargeRepublic.asWritten_needs_workable` |

It can't:

- Say whether a premise about the world is true. That takes evidence.
- Choose between values. It can show that two don't fit together, not which to give up.
- Tell whether the translation is fair to the author. A counterexample may only show that the translation left something out.

## License

[MIT](LICENSE)

# Brief: a viewer for the argument library

Build a viewer in `viewer/` so that a person who has never seen Lean can open any argument and dig down until they understand it.

**Background.** This library holds everyday and political arguments checked in Lean. The value is in the defining: vague words are split into precise phrases, tested on concrete cases, broken and repaired. Arguments share phrases and commit to claims about shared worlds, so a new argument can break an older one. The aim is hundreds of arguments that correct each other. AI updates it through Lean and scripts; people need to see it.

**Data.** Read `docs/library-format.md`. The viewer reads `library.json` at the repo root (`scripts/library check` writes it) and reloads when the file changes. Expect empty lists, nulls and ids that point nowhere. Design for hundreds of arguments and a few thousand results.

**What it has to do**
- Start from areas and arguments, with search. Arguments nest through `partOf`.
- An argument page reads like prose: the question, what it says, its source, each step with its verdict in plain words, premises marked as fact, value or meaning, the opponent's best reply, and where the digging stopped. Challenges waiting for a person stand out.
- Every step opens into the result behind it, what that uses, and so on to the bottom. Plain English first, Lean folded away.
- A word page ("free") shows the ideas behind it, the cases that tell them apart (from `tables`) and who uses each.
- Claims show what they clash with and why. Corrections read as a history.
- A map shows how arguments connect through shared phrases and results. Draw the neighbourhood of what's selected, not everything.
- Every page has its own URL, and back and forward work.

**Constraints.** Touch only `viewer/` and `.claude/launch.json`. Few dependencies, no backend beyond a local dev server, read-only. Light and dark, phone and desktop widths, keyboard. Don't commit or run anything that discards files: nothing in this repo is committed yet.

**Done when** the dev server runs from `.claude/launch.json`, you've gone from the front page down to a single theorem and back in the browser, it holds up with a few hundred generated arguments, and David has the link and a screenshot.

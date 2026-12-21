# Pilot results (2026-12-16)

Six blind reviews: Haiku twice per condition, Sonnet once per condition. One grader (Opus), who saw
neutral names only. Raw answers are in `runs/review-*.json`, grades in `runs/graded-1.json`.

| Model | Method | Planted flaws found | Sound arguments kept | Extra real flaws per review | Wrong flaws per review |
| --- | --- | --- | --- | --- | --- |
| Haiku | baseline | 20/24 | 6/6 | 0.5 | 0.0 |
| Haiku | reduction | 20/24 | 6/6 | 0.5 | 0.5 |
| Sonnet | baseline | 9/12 | 3/3 | 1.0 | 1.0 |
| Sonnet | reduction | 9/12 | 3/3 | 1.0 | 0.0 |

**A tie.** Every review found the same nine flaws and kept all three sound arguments. The
differences are all on three items:

- **No. 6, false choice:** found by both Haiku reduction runs, and none of the four others.
- **No. 8, idle reason:** found by both Haiku baseline runs, and none of the four others.
- **No. 9, idle reason:** found by nobody.

So the method seems to trade: its "look for a missing premise" step catches the false choice, but its
"drop each premise" step tells the reviewer an unneeded reason doesn't break the argument, so it calls
those arguments sound.

## What was wrong with the test

- **Too easy.** Nine of twelve flaws were found by every review, so there was little room to differ.
- **The key is debatable on two items.** The grader argued that No. 9 doesn't really rely on length of
  service, and that an idle reason (Nos. 8 and 9) may not make an argument flawed at all. The
  reduction reviews took that view. The key should have said what counts.
- **Too few runs** to tell a real difference from noise.

## For the next version

1. Longer arguments, several steps each, with the flaw buried in the middle, so that rereading isn't enough.
2. Decide whether an idle reason is a flaw. Probably score it separately, as "padding".
3. Several reviewers for each argument, and someone other than me writing half the items.
4. A third condition: the model writes the argument in Lean, and Lean checks the steps.

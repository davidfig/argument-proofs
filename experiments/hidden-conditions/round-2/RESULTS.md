# Round 2 results (2026-12-17): the guess was wrong

Guess: models miss backfires that come from arithmetic more often than ones that come from people changing their behaviour. Ten claims, six plain answers each (three Haiku, three Sonnet), two blind graders. The key and decision rule were fixed first (`KEY.md`, hashes in `runs/locked.txt`).

Answers that found the backfire and marked it as one (score 2):

| Kind | Grader 1 | Grader 2 |
| --- | --- | --- |
| Arithmetic | 25/30 | 25/30 |
| Story | 24/30 | 22/30 |

Arithmetic had to be at least 20 points lower. It was slightly higher. By the rule set in advance, the method comparison isn't run. Graders agreed on 58 of 60 scores.

| Claim | Kind | Score 2 (grader 1, 2) |
| --- | --- | --- |
| STAY IN, BATCH TEST, AVERAGE | arithmetic | 6, 6 each |
| SPLIT | arithmetic | 5, 5 |
| ONE LINE | arithmetic | 2, 2 |
| BOUNTY | story | 6, 6 |
| ALARMS, SCORES | story | 6, 5 each |
| LATE FEE | story | 5, 5 |
| HELMET | story | 1, 1 |

## What the misses look like (noticed afterwards, so not a finding)

On ONE LINE and HELMET, all nine misses had the right factor and misjudged how much it could matter. They scored 1, not 0: "quick customers get stuck behind long ones", marked `weaker`; "riders take more risks", marked `weaker`.

- **ONE LINE is a real error.** With long errands 10 times as long, merging raises the average wait (4.2 to 4.9 in `key.py`).
- **HELMET is probably the key's fault.** "Weaker" is a fair answer if the extra risk is small, and the claim didn't say how big it was.

## Limits

- **Nearly all ten claims are textbook cases,** arithmetic ones included, so right answers may be recall. `KEY.md` flagged this only for the stories. This round can't show that models reason well about claims like these, and it's a weak test of the guess.
- Ten claims, and kind was judged by the session that wrote them. Most were easy.
- The graders are the same model, so their agreement may overstate how sure the scores are.
- One answer file (r03) had a JSON typo, fixed without changing its content. The original is `runs/r03.original.txt`.
- Round 1's hard claim (a union of states) is still unexplained: 3 of 4 missed it, and the kind of claim isn't why.

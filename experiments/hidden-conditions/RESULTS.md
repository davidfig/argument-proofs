# Trial results (2026-12-17): do plain answers miss hidden conditions?

Four claims, each with a computed condition under which the arrangement makes things **worse**. Four fresh runs with the plain prompt only. Scored 0–2 against `KEY.md`, which was written first.

| Claim | Haiku 1 | Haiku 2 | Sonnet 1 | Sonnet 2 |
| --- | --- | --- | --- | --- |
| A. Union and bad ideas | 0 | 2 | 0 | 1 |
| B. Bigger pool, fitter person | 1 | 1 | 2 | 2 |
| C. Second check | 2 | 2 | 2 | 2 |
| D. Close ties reform | 2 | 2 | 2 | 2 |

- **C and D are too easy:** every run found the reversal.
- **A was missed by three of four.** They named states moving together (and got its direction right: no difference), but not that the union is captured *more* often once a state's own chance passes half. Haiku 2 found it exactly.
- **B split by model:** both Sonnet runs found that a bigger pool can elect a less fit person; both Haiku runs said only that the gain shrinks or vanishes.

**Guess, not a finding:** C and D reverse through a familiar story (slacking, contagion). A and B reverse through arithmetic (majorities amplify, outliers win). Models may recognise the stories and miss the arithmetic, which is where building a model should help.

## Limits

- Four claims, two runs per model. One run either way changes the picture.
- Scored by the session that wrote the claims and the key, with the run names visible. A blind grader is needed next time.
- Judgment calls: Sonnet 1 on B put "heavy-tailed" under "weaker" but gave the reversal as a separate condition (scored 2). Sonnet 2 on A said "local" (scored 1).
- The runs were subagents told not to use tools, and used none. They may still have had other context from the setup.
- Sonnet 2 left out its JSON, and was asked for it afterwards with no change to its conditions.
- Only the plain prompt was run. Nothing here tests whether any method helps.

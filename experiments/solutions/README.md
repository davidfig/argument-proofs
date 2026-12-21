# Do the solutions hold on cases nobody here chose?

One agent, shown none of the definitions, wrote 30 cases with its own verdicts. Two others put each case into the model from `FORMAT.md`, without seeing the verdicts. Lean then worked out the answer at every setting of the open questions. The definitions were frozen first, and how it would be scored was fixed before the cases were read.

```bash
cd experiments/solutions
python3 score.py round1/cases.json round1/verdicts.json round1/translation1.json round1/translation2.json
```

## Round 1, 2026-12-21

| | Clear cases | Right | Opposite | Undecided |
|---|---|---|---|---|
| How someone is ruled | 7 | 3 | 0 | 4 |
| Whom a system jails | 7 | 3 | 0 | 4 |
| Getting free by force | 6 | 5 | 0 | 1 |

- **The translations agreed** on the answer in 29 of 30 cases.
- **Only 9 of 30 cases fit** the model cleanly, by either translator's count.
- **Ten cases were ones people disagree about.** The model left 3 of them open in one translation and 2 in the other, and gave a firm answer to the rest.

The verdicts are an AI's, and so are the translations. Agreement between two of them may be a shared habit. Now that these cases have been read, they can't be used to test a repair: that needs new ones.

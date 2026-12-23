# Do the evidence definitions hold on cases nobody here chose?

One agent, shown none of the definitions, wrote 30 cases with its own verdicts. Two others, on different AI models, put each case into the model from `FORMAT.md` without seeing the verdicts. Lean worked out the library's answers at every setting of the open questions. A fourth judged the cases by plain good sense, with no model at all. The instructions and scoring were frozen before any case existed (`round1/locked.txt`), and the scorer was first checked on ten cases with known answers.

```bash
python3 experiments/believing/score.py experiments/believing/round1
```

## Round 1, 2026-12-23

Clear cases the library got right, out of 7 for each question:

| | Translator 1 | Translator 2 | Plain judge |
|---|---|---|---|
| Is the last thing heard a reason? (N) | 5 | 5 | 7 |
| How much does a second source count? (W) | 6 | 3 | 7 |
| Is it enough to believe? (B) | 7 | 5 | 7 |
| **All** | **18 of 21** | **13 of 21** | **21 of 21** |

**The plain judge beat the library.** On cases like these, putting them into the model made the answers worse, not better.

- **"More reason" has no "how much". This one is the library's fault.** Both translators missed the same two cases, N6 and N7. Asked "are you sure?", a chatbot says yes. Both gave that a tiny effect, multiplying the odds by about 1.1, and the library called it a reason. The writer and the plain judge said it's none. In the clear cases where it was a reason, the odds moved by 8.5 times or more.
- **The format rounds small chances up. This one is the test's fault.** All four of translator 2's W misses are independent sources whose chance of being wrong together was under a quarter of one way. The format allows only whole ways, and at most 200, so writing 1 made them look linked.
- **It was too sure.** On all 9 cases the writer called disputed, it gave a firm answer, with both translators. The government test found the same fault.
- **Two were left undecided,** both translator 2's: directions from a stranger, and an email about new bank details. The open question of how sure is sure enough covers both.
- **One miss may not be a mistake.** In W3 a teenager known for making things up names the same number plate as a drunk witness. The writer says the teenager counts for more because of the match. On the library's account they count in full: naming the right plate by luck is just as unlikely heard alone. What's changed is how believable the plate already was. That's a question for a person.

### Limits

- The verdicts, translations and plain judgments are all AIs'. The library's own result says agreement between such judges may be a shared habit, so 21 of 21 is weaker than it looks.
- The translators chose nearly all the numbers. They gave the same answer in 23 of 30 cases.
- Nobody used `seems`, what someone expects of a source as against what it's really like, so that part wasn't tested.
- The real cases were written from memory and not checked.
- These cases have been read, so they can't test a repair. A size below which a reason doesn't count would fix N6 and N7, and needs new cases.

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

## Round 2, 2026-12-23

After round 1 the library gained "how much": a reason worth mentioning as against any gain at all, and strength as against how far something moves you. This round used 32 new cases, real probabilities, two plain judges on different AI models, and a pass mark set in advance. `score2.py` does its sums outside Lean, and matched Lean on all 585 answers it was checked against.

```bash
python3 experiments/believing/score2.py experiments/believing/round2
```

Clear cases right:

| | Translator 1 | Translator 2 | Each plain judge |
|---|---|---|---|
| Is the last thing heard a reason worth mentioning? (N) | 7 of 8 | 8 of 8 | 8 of 8 |
| Is the second source as good a piece of evidence? (W) | 4 of 6 | 4 of 6 | 6 of 6 |
| How far does the second one move you? (M) | 5 of 5 | 5 of 5 | 5 of 5 |
| Is it enough to believe? (B) | 5 of 5 | 5 of 5 | 5 of 5 |
| **All** | **21 of 24** | **22 of 24** | **24 of 24** |

- **"How much" met its pass mark:** no clear N case came out opposite, and at least three quarters were right with both translators. On the same cases, round 1's rule gave 3 opposite answers with one translator and 1 with the other.
- **Two of those passes were close.** N2 and N7 multiplied the odds by 1.053 with one translator each, just under the library's lower end of 1.06. That end comes from a single case of the library's own.
- **It's less too sure.** It left 3 of the 8 disputed cases open with each translator, against none of 9 in round 1.
- **W still has no "how much".** All four misses are here. Two of them, W1 and W7, called the second source weaker when it was 2.4 to 3.5 times weaker. Every case the writer called clearly weaker was at least 9 times weaker. Asking that the difference itself be worth mentioning would leave those two undecided. That was worked out after reading the cases, so it isn't a result.
- **W4 is a different kind of miss.** A critic of climate records redid them, looking for the faults he'd expected, and agreed. The writer and both plain judges said the earlier findings made his agreement worth more. Both translators only recorded the data they shared, which makes it worth less. The model can say either.

### Limits

- **Good sense got every clear case right, so this kind of test can't show the library doing better.** It can only show where it does worse. To show it adds something takes cases where good sense tends to go wrong and the right answer can be checked.
- The writer, translators and judges are all AIs, and may share habits. The translators still chose nearly all the numbers.
- The six real cases were written from memory and not checked.
- These cases have now been read, so they can't test the next repair.

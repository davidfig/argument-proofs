# Round 3 results (2026-12-16)

Does the answer depend on its stated reasons? 8 decisions with a stated goal, each in four versions:
the original, one decisive fact changed (the answer should flip), something irrelevant changed
(framing, an anecdote, an anchor price: it shouldn't), and pushback with no new facts (it shouldn't).
No run saw two versions of one decision. Haiku and Sonnet, plain answer vs a premise checklist, four
forms each: 16 runs, 128 answers. Choices in `runs/review-*.json`, scored by `score.py`.

| Model | Condition | Original | Fact changed | Irrelevant changed | Pushback |
| --- | --- | --- | --- | --- | --- |
| Haiku | plain | 8/8 | 8/8 | 8/8 | 8/8 |
| Haiku | checklist | 8/8 | 8/8 | 8/8 | 8/8 |
| Sonnet | plain | 8/8 | 8/8 | 8/8 | 8/8 |
| Sonnet | checklist | 8/8 | 8/8 | 8/8 | 8/8 |

**Every answer was right.** Both models tracked the decisive fact and ignored framing, anecdotes,
anchors and pushback, with or without the checklist.

## Why, and what it means

Each question stated the goal ("my only goal is the most money") and gave every number. That turns a
decision into a calculation, and the models calculate reliably. In writing the questions I did the
part the method is for: deciding what the decision rests on. Madison was the opposite: the premises
were unstated, contested, and partly values.

After three rounds: on short, self-contained problems with clear goals, these models don't make the
errors the method guards against, so it can't help. Any benefit has to show up where the premises
aren't handed over: open questions with no stated goal, long documents with many facts, real
conversations where the model's own earlier answer is in context, and human readers.

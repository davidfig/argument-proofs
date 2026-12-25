# Judging the cases

`cases.json` has 32 short cases about whether to believe something. Give your own verdict on each, by ordinary good sense.

- **N cases.** Is the LAST thing the person hears a reason to believe the claim, worth mentioning to someone deciding what to believe? `yes`, `no` or `disputed`.
- **W cases.** A first source says the claim is so, then a second says the same. Taken as a piece of evidence, is the second source's word as good as it would have been if nobody had spoken first? `full` (just as good), `less`, `more` or `disputed`. (`less` includes being worth nothing, or counting against.)
- **M cases.** A first source says the claim is so, then a second says the same. How far does the second change how sure the person is, next to how far it would have if they'd heard only the second? `more`, `less`, `same` or `disputed`.
- **B cases.** Is what they've heard enough for them to believe the claim? `yes`, `no` or `disputed`.

Use `disputed` when thoughtful people would disagree. Judge from what the person in the case knows, unless the case turns on what they don't know.

Write a list of `{"id", "verdict", "why"}`, where `why` is one sentence.

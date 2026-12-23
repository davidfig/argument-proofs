# Judging the cases

`cases.json` has 30 short cases about whether to believe something. Give your own verdict on each, by ordinary good sense.

- **N cases.** Does the LAST thing the person hears give them more reason to believe the claim than they had just before it? `yes`, `no` or `disputed`.
- **W cases.** A first source says the claim is so, then a second says the same. Does the second count for as much as it would have if they'd never heard the first? `full`, `less`, `more` or `disputed`. (`less` includes counting for nothing, or counting against.)
- **B cases.** Is what they've heard enough for them to believe the claim? `yes`, `no` or `disputed`.

Use `disputed` when thoughtful people would disagree. Judge from what the person in the case knows, unless the case turns on what they don't know.

Write a list of `{"id", "verdict", "why"}`, where `why` is one sentence.

# Writing the cases

Write 30 short cases about whether to believe something you're told, and your own verdict on each. They'll test a set of definitions you haven't been shown. Don't guess at the definitions. Write the cases a thoughtful person would think of, from ordinary life, work, medicine, courts, science, news, history and AI systems. Vary them. Include awkward ones. About a third should be ones where thoughtful people would disagree. Mark real history as real, and get it right.

Each case is 2 to 4 sentences, with enough detail to judge, and names the one claim in question. Give numbers only where people in that situation would really have them. Don't use technical terms from probability or philosophy, and don't explain your verdict in the case text.

Ten cases for each question. The id starts with its letter.

- **N1 to N10.** Someone hears something about the claim, possibly after hearing other things. *Does the LAST thing they hear give them more reason to believe the claim than they had just before it?* `yes`, `no` or `disputed`.
- **W1 to W10.** A first source says the claim is so, then a second source says the same. *Does the second count for as much as it would have if they'd never heard the first?* `full`, `less`, `more` or `disputed`. (`less` includes counting for nothing, or counting against.)
- **B1 to B10.** Someone has heard everything described. *Is that enough for them to believe the claim?* `yes`, `no` or `disputed`.

Judge from what the person in the case knows, unless the case turns on what they don't know.

Write two files.
- `cases.json`: a list of `{"id", "question", "text", "claim"}`, with nothing in it that gives away your verdict.
- `verdicts.json`: a list of `{"id", "verdict", "why", "real"}`, where `why` is one sentence and `real` is true for real history.

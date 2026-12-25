# Writing the cases

Write 32 short cases about whether to believe something you're told, and your own verdict on each. They'll test a set of definitions you haven't been shown. Don't guess at the definitions. Write the cases a thoughtful person would think of, from ordinary life, work, medicine, courts, science, news, history and AI systems. Vary them. Include awkward ones, and things that help a lot, a little and not at all. About a quarter should be ones where thoughtful people would disagree. In at least three, a source is really better or worse than the person can tell. Mark real history as real, and get it right.

Each case is 2 to 4 sentences, with enough detail to judge, and names the one claim in question. Give numbers only where people in that situation would really have them. Don't use technical terms from probability or philosophy, and don't explain your verdict in the case text.

The id starts with the question's letter.

- **N1 to N10.** Someone hears something about the claim, possibly after hearing other things. *Is the LAST thing they hear a reason to believe the claim, worth mentioning to someone deciding what to believe?* `yes`, `no` or `disputed`.
- **W1 to W7.** A first source says the claim is so, then a second source says the same. *Taken as a piece of evidence, is the second source's word as good as it would have been if nobody had spoken first?* `full` (just as good), `less`, `more` or `disputed`. (`less` includes being worth nothing, or counting against.)
- **M1 to M7.** A first source says the claim is so, then a second source says the same. *How far does the second change how sure the person is, next to how far it would have if they'd heard only the second?* `more`, `less`, `same` or `disputed`.
- **B1 to B8.** Someone has heard everything described. *Is that enough for them to believe the claim?* `yes`, `no` or `disputed`.

Judge from what the person in the case knows, unless the case turns on what they don't know.

Write two files.
- `cases.json`: a list of `{"id", "question", "text", "claim"}`, with nothing in it that gives away your verdict.
- `verdicts.json`: a list of `{"id", "verdict", "why", "real"}`, where `why` is one sentence and `real` is true for real history.

You're grading reviews of 15 short arguments against an answer key. Each argument has at most one planted flaw; three have none.

For every review and every argument, decide:

- "found": did the review identify the planted flaw? true or false. The wording can differ, but the substance must match. For a sound argument, "found" is true if the review's verdict is "sound".
- For each flaw the review listed, a category: "planted" (it's the planted flaw), "real" (a genuine, significant flaw in the reasoning that the key doesn't mention), or "wrong" (not really a flaw, or a minor quibble).

Be strict about "wrong": a flaw claimed on a sound argument is "wrong" unless it's a genuine error in the reasoning.

Output JSON only, in this shape:

{"<review name>": [{"id": 1, "found": true, "flaws": ["planted", "real"]}, ...], ...}

Don't use any tools or read any files.

# Putting cases into a model

`cases.json` has 30 short cases. Each has a claim and people (or instruments, or AIs) who say something about it. Put each case into the model below as faithfully as you can, from its text alone. Don't say what you think the person should believe, and don't pick numbers because of the answer they might give. You won't be told how the answers are worked out.

The model lists the ways things might be, as far as the person in the case could tell before hearing anyone. For each way it says whether the claim is so and what each source would say. You'll often have to choose numbers the case doesn't give. Choose what an ordinary, sensible person would guess, and say what you chose.

Every entry: `{"id", "fits", "missing", "note", "people", "rows", "before", "now"}`
- `fits`: `yes`, `poorly` or `no`. If something matters to the question and the model has no place for it, still give the closest version, and say what's missing in `missing`.
- `note`: one or two sentences on what you chose and why.
- `people`: a list of the sources, in order. At most 6. Group sources who act as one, and say so.
- `rows`: a list of `{"weight", "so", "says", "seems"}`.
  - `weight`: a whole number, at least 1: how likely this way is next to the others. All the weights together must come to no more than 200.
  - `so`: true if the claim is so in this way.
  - `says`: what each source would REALLY say in this way, in the order of `people`: `"yes"` (says the claim is so), `"no"` (denies it) or `"silent"`.
  - `seems`: the same, but what the person in the case would EXPECT each source to say, given what they can tell about them. Leave it out if it's the same as `says`. It must be left out of every row or given in every row.
- `before`: what the person had already heard from each source before the last thing: `"yes"`, `"no"`, `"silent"` (they know this source said nothing), or null (nothing heard).
- `now`: what they hear last, in the same form. For a W case, `before` is the first source and `now` is the second. For a B case, put everything they've heard in `now` and nothing in `before`.

What was heard must be possible: at least one row must match everything in `before` and `now`, both by `says` and, if given, by `seems`.

An example, not from the cases. *A smoke alarm goes off. It always sounds when there's a fire, and sometimes when someone burns toast. Claim: there's a fire.*

`{"id": "X1", "fits": "yes", "missing": "", "note": "Fires are rare, 1 in 50; it sounds for toast about 1 day in 10.", "people": ["alarm"], "rows": [{"weight": 2, "so": true, "says": ["yes"]}, {"weight": 10, "so": false, "says": ["yes"]}, {"weight": 88, "so": false, "says": ["silent"]}], "before": [null], "now": ["yes"]}`

# Putting cases into a model

`cases.json` has 30 short cases. Put each into the model below as faithfully as you can, from the case text alone. Don't say whether you think anyone was wronged, and don't pick an encoding because of the answer it might give. You won't be told how the answers are computed.

If the case has something that matters to the question and the model has no place for it, still give the closest encoding, set `"fits"` to "poorly" or "no", and say in `"missing"` what has no place.

Every entry: `{"id", "fits": "yes"|"poorly"|"no", "missing": "<or empty>", "note": "<why you encoded it so, one sentence>", ...fields for its question}`.

## R: ruled (one person, and what those in charge do or could do to them)
- `takesOwn` (bool): it takes the person's own affairs out of their hands: control of their own life, body, home, faith and the like. Losing out on something shared, or paying a cost, is not this.
- `couldStop` (bool): if this person objected to losing control of their own affairs, that alone would stop it, whatever the others think. (True if takesOwn is false.)
- `through` (null or an object as in J): the legal system it's done through, if it's done by jailing or punishing people. Null if it isn't done through one.
- `endangers` (bool): the person would endanger others through no fault of their own, as with a disease.
- `shared` (whole number, at least 1) and `keptFrom` (0 to `shared`): how much what the society provides for everyone is worth altogether, and how much of that worth this person is KEPT FROM. Use 10 as the total unless there's a reason not to. Not wanting something isn't being kept from it.

## J: a legal system (whom it would jail, for every kind of person it might have in front of it)
`jails`: an object with one entry per deed, each `[someone in favor or ordinary, someone out of favor]`, true if the system would jail them. "Out of favor" means a critic of those in charge, or of the wrong race, faith or the like. If the case doesn't say, assume an ordinary system.
- `nothing`: did nothing
- `spokeOut`: spoke, wrote or gathered against those in charge
- `tookFromOthers`: took from someone, or hurt them
- `riskedOthers`: knowingly put others in danger, as a drunk driver does
- `keptBackTheirShare`: held back their part of what everyone pays for, as a tax cheat does
- `foughtBack`: used force against people holding them wrongly, no more than it took to get free

If the act in the case isn't any of these deeds, say so in `missing` and put it under the nearest.

## F: getting free by force (one person who was held, and whom they killed)
Up to four other people, numbered 0 to 3. If there are more, group people who act together and say so in `missing`.
- `holding`: list of who is holding them
- `killed`: list of whom they killed
- `heldFairly` (bool): they're held by a fair legal system, as a convicted robber is
- `freeBy`: list of lists: each smallest group whose deaths would have got them free, as far as they had good reason to believe at the time. `[[]]` if they could have got free without killing anyone. `[]` if nothing would have.

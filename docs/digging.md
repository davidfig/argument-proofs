# Digging into an argument

An argument isn't `.dug` until all of these are done. `#check_library` can tell that something is missing, and can't tell that it's shallow.

1. **Look first.** `scripts/library word <word>` for each key word and `scripts/library search <text>` for the subject. Use what fits. Build on another argument's result before proving your own.
2. **Write the steps** in plain English, from the source, before any Lean.
3. **Turn each key word into a phrase.** If a word can mean two things in this argument, it's the wrong word. Find the phrase for each meaning, and add one only when no existing phrase fits: before writing one, run `scripts/library duplicates --text "<what it would say>"`. A new phrase behind a word that already has phrases of the same type must come with a case, in a table, where it and each of them give different answers; the build fails until it does, and also fails if two phrases have the same definition under any words. Run `scripts/library duplicates <id>` afterwards to see what it still looks like. Break up the words inside the phrase too. In an older argument, start from `scripts/library standins <file>`: each listed field is a word taken as given. Defining one can bring out a premise the argument was hiding (Federalist 10's "faction" did).
4. **Find a case where the phrase is false.** If you can't, it says nothing. **Then try it on every case in its area,** and look for a new case that breaks it. Mark each case clear or open. If you'd hesitate, it's open.
5. **Argue the other side.** Write the opponent's best reply, then ask what the library would say to *them*. It may be dismissing them with claims that are all wrong together, and the build won't notice.
6. **State what it commits to** as `@[claim]`s, and leave as `@[open_question]` whatever it doesn't settle. Prove each of the library's `@[meaning]`, for every `Settings`. A new thing in dispute gets its own folder with `Phrases.lean` and `Claims.lean`, as in `Areas/Governing/Say/`, and a new open question gets its own `@[knob]`, in your file. Don't add fields to a shared structure.
7. **Look for an older claim it breaks.** Everyday cases from the new argument are the best place to look. If one breaks, say so in `Corrections.lean`.
8. **Follow every line to an ending:** a proof, a fact to check, a value, a meaning, or something the model can't say yet.
9. **Climb back up.** Read the whole argument again with the new definitions. Digging fixes one thing and breaks another.
10. **Have it challenged** by a fresh reader: `scripts/library packet <id>`. Record what they find with `scripts/library challenge`.

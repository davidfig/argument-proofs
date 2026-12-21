# Round 2 results (2026-12-16)

Sonnet, three conditions: normal review, the reduce-and-test method in prose, and the method plus Lean.
Two runs each. One prose-method run was first stopped by Anthropic's safeguards, which read "writing
out your working first" as a request for private reasoning. It was rerun in a separate session with a
prompt that says what the test is for (only the final answer and the visible checklist steps count),
and finished normally (`runs/review-R.json`).

**Every run got everything right.** All six found all six planted flaws, kept both sound arguments
sound, named the crux of all three recommendations and gave the right advice. Checked by eye against
`key.json`; no grader was needed. Raw answers: `runs/review-*.json` (labels in `runs/labels.json`).

## What Lean did

The Lean runs wrote 6 and 8 short files (`runs/lean-*`): arithmetic checks (base rate, the budget, the
insurance worst case, refinancing break-even, the app's cost) and one counterexample (three effects each
under a threshold that sum past it). Every check confirmed what the model had already worked out in its
head. Lean changed no answer.

## What this means

- The items are still too easy for Sonnet. Base-rate neglect, double counting and survivorship bias are
  textbook traps, and the model recognises them on sight.
- A tie at the ceiling says nothing either way about the hypothesis.

## For round 3

Choose items the normal review gets **wrong** first (adversarial filtering): write or collect many, run
the baseline several times, keep only the ones it fails, then see whether the method or Lean fixes them.
Real, long documents (a business case, a policy paper) are likelier to have such items than puzzles I
write, and a weaker model (Haiku) leaves more room.

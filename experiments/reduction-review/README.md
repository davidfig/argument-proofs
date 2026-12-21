# Does reducing an argument help a model find its flaws?

A small test of the method from `Arguments/Federalist10`: break an argument into its premises,
drop each one, look for a counterexample, and check for shifting words and circular reasons.

## Setup

- `arguments.md`: 15 short arguments. Twelve have one planted flaw (two each of hidden premise,
  false choice, idle reason, equivocation and conclusion beyond the evidence, plus one invalid step and
  one circular reason). Three have no flaw, to catch false alarms.
- `key.json`: the planted flaw for each. Reviewers never see it.
- `prompts/baseline.md` and `prompts/method.md`: the two conditions. Both say claiming a flaw that
  isn't there counts against you, and both allow written working first, so the method doesn't just
  get more room to think. The output format is the same, so the grader can't tell them apart.
- `prompts/grade.md`: the grader sees the key and the final answers only, under neutral names.
  `runs/labels.json` maps those names to model and condition.
- `score.py`: tallies the graded results.

Each reviewer runs with only its prompt, with no tools and no other context.

## Running it

1. Run each prompt through each model, and save the JSON after `FINAL` as `runs/<name>.json`.
2. Record each name's model and condition in `runs/labels.json`, as `model-condition-run`.
3. Grade with `prompts/grade.md` and save the result as `runs/graded-<n>.json`.
4. `python3 score.py runs/graded-*.json`

## Limits

- I wrote the arguments and the key, knowing the method. They may suit it.
- 15 arguments and a handful of runs: a pilot, not a result.
- The grader is a model too, and may share blind spots with the reviewers.

"""Score graded runs: python3 score.py runs/graded-*.json

Each graded file maps a review name to a list of per-argument grades. Names are written
as <model>-<condition>-<run> in runs/labels.json, so the grader never sees the condition."""
import json, sys, collections
labels = json.load(open('runs/labels.json'))
key = json.load(open('key.json'))
totals = collections.defaultdict(collections.Counter)
for path in sys.argv[1:]:
    for name, grades in json.load(open(path)).items():
        model, condition, _ = labels[name].split('-')
        t = totals[(model, condition)]
        t['reviews'] += 1
        for g in grades:
            flawed = key[str(g['id'])]['flaw'] != 'none'
            t['planted found' if flawed else 'sound kept'] += g['found']
            t['planted total' if flawed else 'sound total'] += 1
            for c in g['flaws']:
                t[c] += 1
print(f"{'model':8}{'method':10}{'found':>9}{'sound ok':>10}{'extra real':>12}{'wrong':>7}")
for (model, condition), t in sorted(totals.items()):
    n = t['reviews']
    print(f"{model:8}{condition:10}"
          f"{t['planted found']:>4}/{t['planted total']:<4}"
          f"{t['sound kept']:>5}/{t['sound total']:<4}"
          f"{t['real'] / n:>12.1f}{t['wrong'] / n:>7.1f}")
print("\nfound and sound ok are totals across runs; extra real and wrong are per review.")

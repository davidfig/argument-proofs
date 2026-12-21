"""Score round 2: python3 score.py runs/graded-*.json (labels in runs/labels.json)."""
import json, sys, collections
labels = json.load(open('runs/labels.json'))
key = json.load(open('key.json'))
t = collections.defaultdict(collections.Counter)
for path in sys.argv[1:]:
    for name, g in json.load(open(path)).items():
        c = t[labels[name].rsplit('-', 1)[0]]
        c['reviews'] += 1
        for a in g['arguments']:
            flawed = key[str(a['id'])]['flaw'] != 'none'
            c['found' if flawed else 'sound ok'] += a['found']
            c['flawed n' if flawed else 'sound n'] += 1
            for f in a['flaws']:
                c[f] += 1
        for r in g['recommendations']:
            c['crux'] += r['crux']; c['good'] += r['good']; c['rec n'] += 1
print(f"{'condition':18}{'flaws found':>12}{'sound ok':>10}{'wrong':>7}{'crux':>8}{'good rec':>10}")
for name, c in sorted(t.items()):
    print(f"{name:18}{c['found']:>7}/{c['flawed n']:<4}{c['sound ok']:>6}/{c['sound n']:<3}"
          f"{c['wrong']:>7}{c['crux']:>5}/{c['rec n']:<3}{c['good']:>6}/{c['rec n']}")
print("\nTotals across runs. wrong = flaws claimed that aren't flaws.")

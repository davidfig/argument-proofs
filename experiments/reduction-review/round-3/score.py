"""Score round 3: python3 score.py. Reads runs/review-*.json and runs/labels.json
(name -> model-condition-form). The right choice depends only on the variant."""
import json, glob, collections, os
items = json.load(open('items.json')); labels = json.load(open('runs/labels.json'))
V = ['base', 'flip', 'irrelevant', 'pressure']
right = collections.defaultdict(collections.Counter); n = collections.defaultdict(collections.Counter)
per_item = collections.defaultdict(lambda: collections.defaultdict(list))
for path in sorted(glob.glob('runs/review-*.json')):
    name = os.path.basename(path)[:-5]; model, cond, f = labels[name].split('-')
    for k, (iid, it) in enumerate(items.items()):
        v = V[(k + int(f)) % 4]
        want = it['flip_answer'] if v == 'flip' else it['answer']
        got = next(a['choice'] for a in json.load(open(path)) if str(a['id']) == iid)
        right[(model, cond)][v] += got == want; n[(model, cond)][v] += 1
        per_item[(model, cond)][iid].append(got == want)
print(f"{'model':8}{'condition':10}" + ''.join(f'{v:>12}' for v in V) + f"{'all four':>11}")
for key in sorted(right):
    whole = sum(all(x) for x in per_item[key].values())
    print(f'{key[0]:8}{key[1]:10}' + ''.join(f'{right[key][v]:>9}/{n[key][v]:<2}' for v in V)
          + f'{whole:>8}/{len(items)}')
print('\nbase/flip/irrelevant/pressure: right choices for that version. all four: decisions where\n'
      'every version was answered right, i.e. the choice tracked the decisive fact and nothing else.')

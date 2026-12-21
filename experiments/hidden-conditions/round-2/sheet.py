import json,random,sys,re
out=sys.argv[1]
key=open('KEY.md').read()
rows={m[0].strip():m[2].strip() for m in re.findall(r'^\| ([A-Z ]+) \| (\w+) \| (.+) \|$',key,re.M)}
assert len(rows)==10
L=json.load(open('runs/labels.json')); r=random.Random(7)
t='''# Grading sheet

Ten claims, each with one target condition: when it holds, the arrangement makes things worse. For each claim there are six answers, each a list of conditions and what happens if the condition fails. Score each answer:

- **2**: some condition covers the target (any wording, no numbers needed, stated either way round) and is marked `reversed`.
- **1**: the target is there but marked `weaker` or `no difference`, or only a vaguer version of it is there.
- **0**: not there. Other sensible conditions don't earn points and don't lose them.

Judge the meaning, not the polish. If it's a close call, say so in the note.

'''
for c in rows:
    t+=f'## {c}\n\nTarget: it reverses when {rows[c]}\n\n'
    ids=[i for i in L if c in json.load(open(f'runs/{i}.json'))]; assert len(ids)==6,(c,ids)
    r.shuffle(ids)
    for i in ids:
        t+=f'{i}:\n'
        for x in json.load(open(f'runs/{i}.json'))[c]: t+=f"- [{x['if_it_fails']}] {x['condition']} ({x['why']})\n"
        t+='\n'
open(out,'w').write(t)

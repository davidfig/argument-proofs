import json,re
L=json.load(open('runs/labels.json')); kind=dict(re.findall(r'^\| ([A-Z ]+) \| (arithmetic|story) \|',open('KEY.md').read(),re.M))
G=[json.load(open(f'runs/g{i}.json')) for i in(1,2)]
agree=n=0
for c in kind:
    print(f'{c:11}{kind[c]:11}',*[''.join(f"  {m[0]}:"+','.join(str(g[c][i]['score']) for i in sorted(g[c]) if L[i].startswith(m)) for m in('haiku','sonnet')) for g in G],sep=' | ')
    for i in G[0][c]:
        n+=1; a,b=(g[c][i]['score'] for g in G); agree+=a==b
        if a!=b: print('   differ',i,a,b)
print('agree',agree,'of',n)
for k in('arithmetic','story'):
    for w in('haiku','sonnet',''):
        print(k,w or 'all',*[f"{sum(g[c][i]['score']==2 for c in kind if kind[c]==k for i in g[c] if L[i].startswith(w))}/{sum(1 for c in kind if kind[c]==k for i in g[c] if L[i].startswith(w))}" for g in G])

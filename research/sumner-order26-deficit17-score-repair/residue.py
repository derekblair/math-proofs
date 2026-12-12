import sys,json,pathlib
C=[]
for l in range(1,18):
    bound=8*l-l*(l-1)//2
    M=bound//2
    v=49-l-bound//l
    v23=v-M
    assert M==(l*(17-l))//4
    assert v>=32 and v23>=18
    C.append((l,v,v23))
assert min(x[1] for x in C)==32 and min(x[2] for x in C)==18
d=pathlib.Path(sys.argv[1]);p=d/'Peter-Sumner-D17-N26-ScoreSplit'
old={r['index']:r for r in map(json.loads,(p/'RESIDUE.ndjson').read_text().splitlines())}
assert all(len(r['profile'])==1 and r['profile'][0][0]==15 and r['beta']==28 for r in old.values())
touch=set()
for x in ('NEGATIVE.ndjson','FORWARD.ndjson'):
    for r in map(json.loads,(d/x).read_text().splitlines()):
        i=r['index'];assert i not in touch;touch.add(i)
        assert r['target']==r['pass']+r['miss'] and r['target']<=old[i]['open']
        old[i]['open']-=r['pass']
old={i:r for i,r in old.items() if r['open']}
assert sum(r['open'] for r in old.values())==50268668
pathlib.Path(sys.argv[2]).write_text(''.join(json.dumps(r,sort_keys=True)+'\n' for _,r in sorted(old.items())))
print('EXACT SCORE CASES',C)
print('OVERALL OPEN',50268668,'rows',len(old))
print('LARGEST',[(r['index'],r['open'],r['profile'][0][1]) for r in sorted(old.values(),key=lambda r:-r['open'])[:10]])

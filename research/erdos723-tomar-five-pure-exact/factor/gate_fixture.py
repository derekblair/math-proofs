from json import load
D=load(open('THREE-WITNESS.json'))
for l,W in zip(D['lines'],D['orthogonal']):
    cs=[i for i,t in enumerate(D['labels']) if sum(x*y for x,y in zip(l,t))%3]
    assert len(cs)==9
    catalog={tuple(sorted(t)) for i in cs for t in D['parallel'][i]}
    assert {tuple(sorted(t)) for row in W for t in row}==catalog
    assert all(len({x for t in row for x in t})==27 for row in W)
    print(*[sum(1<<x for x in t) for i in cs for t in D['parallel'][i]])

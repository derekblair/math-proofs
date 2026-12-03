import json, gen43count as g
r=json.load(open('ext43.json')); tot=0; mx=0; per=[]
for name,F,_,bad in r:
    if not bad: continue
    q,cq=g.QD[name]
    for m in bad:
        g.NODES[0]=0; w=g.check([tuple(e) for e in F],m,q,cq); assert w is None
        per.append(g.NODES[0]); tot+=g.NODES[0]
print('vectors',len(per),'total tree nodes',tot,'max',max(per),'median',sorted(per)[len(per)//2])

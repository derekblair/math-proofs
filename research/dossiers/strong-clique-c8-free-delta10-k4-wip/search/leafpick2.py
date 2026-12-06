import json, gen43count as g
r=json.load(open('ext43.json')); per=[]
for name,F,_,bad in r:
    if not bad: continue
    q,cq=g.QD[name]
    for m in bad:
        g.NODES[0]=0; g.check([tuple(e) for e in F],m,q,cq); per.append((g.NODES[0],name,F,m,q,cq))
per.sort(); json.dump(per,open('leafnodes_all.json','w'))
import collections
print(per[0][:4], per[10][:4], per[60][:4])

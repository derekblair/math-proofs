import json, gen43count as g
r=json.load(open('ext43.json')); per=[]
for name,F,_,bad in r:
    if not bad: continue
    q,cq=g.QD[name]
    for m in bad:
        g.NODES[0]=0; g.check([tuple(e) for e in F],m,q,cq); per.append((g.NODES[0],name,F,m,q,cq))
per.sort()
med=per[len(per)//2]; mx=per[-1]
json.dump({'median':med,'max':mx},open('leafpick.json','w')); print(med[:4]); print(mx[:4])

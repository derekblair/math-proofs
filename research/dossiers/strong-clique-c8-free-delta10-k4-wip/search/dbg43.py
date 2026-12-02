import json,sys
exec(open('slot43.py').read().split("res=[];cache={}")[0])
for name,F in d['open'][:200:40]:
    q,cq=QD[name]
    if q!=7: continue
    t,spare=tdata(cq); opts=sorted({(len(S),t[S]) for S in t})
    print(name,F,'spare',spare,'opts',opts,'bad m',BV[len(cq)][json.dumps(sorted(tuple(x) for x in F))][:4])

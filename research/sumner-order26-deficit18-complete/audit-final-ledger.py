import json
import re
import sys
from collections import Counter
from pathlib import Path

h7, safe, late, scaffold_source = map(Path,sys.argv[1:])
raw=sorted(map(json.loads,h7.read_text().splitlines()),key=lambda r:-int(r["w"]))
rows=lambda p:{x["index"]:x for x in map(json.loads,p.read_text().splitlines()) if "index" in x}
old,new=rows(safe),rows(late)
assert len(old)==len(new)==661 and old.keys()==new.keys()
keys=('accepted','queue','extra','longgain','original4','weak2','chain34','fork2')
def residual(r):
    z=r["weight"]-sum(r[k] for k in keys)
    assert z>=0
    return z
def signature(v):
    n,_,_,cs=v
    seq=sorted(cs,key=lambda w:(w[0],w[1],w[2],signature(w)))
    return str(n)+("["+",".join(map(signature,seq))+"]" if cs else "")
def shape(v):
    k,t,inward=1,0,0
    while v[-1]:
        children=v[-1]
        rest=v[0]-1-sum(w[0] for w in children)
        assert 0<=rest<=1
        inward+=rest
        assert sum(w[0]>1 for w in children)==1
        t+=sum(w[0]==1 for w in children)+rest
        v=next(w for w in children if w[0]>1)
        k+=1
    J=v[0]-1
    assert k+t+J+2==18
    return J,k,t,inward

closed=Counter()
remaining=Counter()
totals=Counter()
R=set()
for i,a in old.items():
    b=new[i]
    if a["shape"]!="16":
        assert a==b
        continue
    assert {k:v for k,v in a.items() if k not in ("head2","fork2")}=={k:v for k,v in b.items() if k not in ("head2","fork2")}
    before,after=residual(a),residual(b)
    totals["in"]+=before
    assert after<=before
    if b!=a:
        assert a["head2"] is None and a["fork2"]==0
        assert b["head2"] is not None
        closed[b["head2"]]+=before-after
    if not after:continue
    v,=[y for y in raw[i]['p'] if y[0]==16]
    J,k,t,w=shape(v)
    key=(J,k,t,w,signature(v))
    remaining[key]+=after
    totals["late"]+=after

scaffolds=set(re.findall(r'\{"(16\[.*?\])",9,',scaffold_source.read_text()))
assert len(scaffolds)==7
for (J,k,t,w,s),count in sorted(remaining.items()):
    if J==9:
        assert not w and 1<=t<=3 and s in scaffolds
        R.add(s)
        family="T9-in-median-suffix"
    elif w:
        assert (J,k,t,w)==(8,7,1,1)
        family="one-inward-leaf-in-median-suffix"
    else:
        assert J in (7,8) and ((1<=t<=2) or (t==3 and J==7))
        assert (47-t+1)//2-(k+t+1)>=2*J-2
        assert (46-k-2*t+1)//2-J>=8
        family="out-arborescence-in-median-suffix"
    totals[f"{J}:{w}"]+=count
    print(f"{count}\t{s}\tJ={J}\tk={k}\tt={t}\tin={w}\t{family}")
assert R==scaffolds and len(remaining)==27
assert sum(closed.values())==6360890
assert totals=={"in":6684656,"late":323766,"9:0":245154,"8:0":48658,"8:1":20972,"7:0":8982}
print("LATE_GAINS",json.dumps(closed,sort_keys=True))
print("EXACT",json.dumps(totals,sort_keys=True),"FINAL_RESIDUAL",0)

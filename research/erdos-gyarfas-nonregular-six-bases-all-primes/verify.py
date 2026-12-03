"""Independent exact 3-primary nonregular theta replay."""
from pathlib import Path
from itertools import product, combinations
from runpy import run_path
from localization import bases, data, rank
from math import gcd
from collections import defaultdict
import json

here=Path(__file__).resolve().parent
base=here.parent/'erdos-gyarfas-nonregular-petersen-class-two/verify.py'
if not base.exists():
    base=here.parent/'publish/verify.py'
S=run_path(str(base))
packet=S['packet'];mul=S['mul'];inv=S['inv']
shapes=here.parent/'erdos-gyarfas-six-cubic-class-two-covers/shape-witnesses.json'
if not shapes.exists():shapes=here.parent/'shapes.json'
old=json.loads(shapes.read_text())
for nm,w in json.loads((here/'pivots.json').read_text()).items():
    old.append(dict(name=nm,m=3,W=w))
W=json.loads((here/'words.json').read_text())
higher=json.loads((here/'higher.json').read_text())
assert set(W)=={'t1:2:2','t2:2:2','t2:2:5','t1:3:5','t2:2:3'}

def differences(name,w):
    P,end=packet(dict(name=name,W=w))
    return {mul(y,inv(x))for (a,x),(b,y)in combinations(P,2)if a==b},end

def powers(s):
    v=(0,0,0)
    out={}
    for _ in range(3):
        out[v[0]%3,v[1]%3]=inv(v)
        v=mul(v,s)
    return out

def probe(s,chart,ux,uy,mask):
    D,end=chart
    x,y,_=s;k=gcd(x,y);x,y=x//k,y//k
    def central(u):
        a,b,c=u
        j=mask.get((a%3,b%3))
        if j is None:
            return None
        a,b,c=mul((a,b,c+ux*b-uy*a),j)
        assert a%3==0 and b%3==0
        return x*(b//3)-y*(a//3),c%3
    return central(end),tuple(v for u in D if (v:=central(u)) is not None)

def holds(r,T,e):
    if r is None:return False
    j,z=r
    return j%T==0 and z==0 if e is None else (j+e*z*(T//3))%T==0

for name,words in W.items():
    pivot=next(t for t in old if t['name']==name and t['m']==3)
    D,end=differences(name,pivot['W'])
    assert end[0]==end[1]==0 and end[2]%3==0
    assert all((x%3 or y%3) or (x==y==0 and z%3) for x,y,z in D)
    candidates=words+[t['W']for t in old if t['name']==name and t['m']in(0,3)]
    assert all(len(w) in (4,8,16,32,64) for w in candidates)
    charts=[differences(name,w)for w in candidates]
    tests=0
    for s in sorted(v for v in D if v[0]%3 or v[1]%3):
        mask=powers(s)
        profiles=[probe(s,chart,x,y,mask) for chart in charts for x,y in product(range(3),repeat=2)]
        jmax=max(abs(j)for a,b in profiles for j,c in ((*b,a) if a else b))
        cap=3
        while cap<=3*jmax:
            cap*=3
        T=1
        while T<=cap:
            for e in ([None] if T==1 else [None,1,2]):
                assert any(holds(a,T,e) and not any(holds(z,T,e)for z in b)for a,b in profiles),(name,s,T,e)
                tests+=1
            T*=3
    print(name,'order-three cases:',tests)

# For m a higher power of three, validate the full nine-residue stack.
def offset_table(name,w,allow_null):
    dif,ret=differences(name,w)
    assert ret==(0,0,0) and len(w) in (32,64)
    null=set();D=defaultdict(lambda:defaultdict(set))
    for a,b,c in dif:
        if a==b==0:
            assert c%9
            continue
        if a%3==b%3==0:
            assert allow_null and gcd(a,b)%9
            null.add((a,b,c)if (a,b)>(0,0) else inv((a,b,c)))
            continue
        k=gcd(a,b)*(1 if (a,b)>(0,0) else -1)
        u,v=a//k,b//k
        assert gcd(k,9)==1
        s=pow(u%3 or v%3,-1,3)
        D[u*s%3,v*s%3][u,v].add((2*c-a*b)*pow(2*k,-1,9)%9)
    counts={v:sum(map(len,B.values()))for v,B in D.items()}
    return counts,null

SLOPES={(0,1),(1,0),(1,1),(1,2)}
for name,W1 in higher.items():
    data0=[offset_table(name,w,name=='t1:3:5') for w in W1]
    assert all(len(n)<=1 for _,n in data0)
    assert all(any(d.get(v,0)+3*len(n)<9 for d,n in data0) for v in SLOPES)
    print(name,'higher 3-powers: all four slopes certified')
d,null=offset_table('t2:2:2',next(x['W']for x in old if x['name']=='t2:2:2' and x['m']==0),True)
assert null=={(3,0,1)} and max(d.values())<=4
print('t2:2:2 higher 3-powers: at most 4+3 forbidden residues')

for name,n,E in bases():
    shape={'K33':('T',2,2,2),'5prism':('T',2,2,5),'cube':('T',1,3,5),'3prism':('T',2,2,3)}.get(name)
    if shape is None:continue
    _,V,r=data(n,E)
    assert rank(V[shape],3)==r*(r-1)//2
    print(name,'all commutator directions localized to',shape)

from collections import defaultdict
import os
from pathlib import Path
from subprocess import run, Popen, PIPE
from tempfile import TemporaryDirectory
P=Path(__file__).resolve().parent

def omega(Y):
    return sum((y+8)%3!=0 for y in Y)

def align(Y,k,uniform=False):
    O={x for x,y in enumerate(Y) if (y+8)%3}
    seeds=([0,a] for a in range(1,64)) if k==1 else (
        [0,a,b,a^b] for a in range(1,64) for b in range(a+1,64) if b<(a^b))
    B=[]
    for H in seeds:
        base=len(H)
        for x in range(1,64):
            if x not in H:
                H.extend(x^t for t in H[:])
        assert len(set(H))==64
        c=[sum(t in O for t in H[i:i+base]) for i in range(0,64,base)]
        if uniform and any(x not in (0,base) for x in c):
            continue
        B.append((sum(x>0 for x in c),tuple(Y[i] for i in H)))
    return min(B)[1]

def data(bank):
    return ''.join(' '.join(map(str,y))+'\n' for y in bank)

from itertools import product
from runpy import run_path
Y=align(run_path(str(P/'rank-six-144-t4-scalar.py'))['root'],2)
G={i for i,y in enumerate(Y) if y!=-8}
assert len(G)==32
o=min(G)
L={x^o for x in G}
g=lambda x:int(Y[x^o]==-12)
polar=lambda x,y:g(x)^g(y)^g(x^y)^g(0)
assert all(polar(x,y^z)==polar(x,y)^polar(x,z) for x,y,z in product(L,repeat=3))
maps=[]
for v in sorted(L-{0}):
    M={x:x^(v if polar(x,v) else 0) for x in L}
    assert len(set(M.values()))==32
    T=next(t for t in L if all(g(z^t)==g(x) for x,z in M.items()))
    assert all(g(M[x]^T)==g(x) for x in L)
    maps.append(M)
seen=set(); reps=[]
for v in sorted(L-{0}):
    if v in seen:
        continue
    O={v}; F=[v]
    while F:
        x=F.pop()
        for M in maps:
            y=M[x]
            if y not in O: O.add(y); F.append(y)
    seen|=O
    reps.append((v,len(O)))
assert sorted(n for v,n in reps)==[1,30]
a=min(set(range(64))-G)
with TemporaryDirectory() as d:
    A=str(Path(d)/'U')
    V=str(Path(d)/'V')
    for exe,src in ((A,'rootzero-U-small'),(V,'v-tag-orbits')):
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-144-{src}.cpp'),'-o',exe],check=True)
    U=run([A],text=True,stdout=PIPE,check=True).stdout
    profiles=[]
    for line in U.splitlines():
        if ',' in line:
            profiles.append(tuple(map(int,line.split()[0].split(','))))
    assert all(S+D>10 or D>2 for A,S,D,wt in profiles)
    assert all(wt not in (22,42) for A,S,D,wt in profiles)
    tags=''.join(str((1<<a)|(1<<(a^v)))+'\n' for v,n in reps)
    lines=run([V,'8','-2','2'],input=data([Y])+tags,text=True,stdout=PIPE,check=True).stdout.splitlines()
    hist=sorted(tuple(map(int,l.split())) for l in lines if l[0].isdigit())
    assert [l for l in lines if l[0].isalpha()]==['root 1 row 1','joined 1/1']
    assert [(p+q,s,t,w,j) for p,q,s,t,w,j in hist]==[
        (2,0,2,22,16),(2,4,6,30,1536),(2,4,10,36,8640)]
print('Both two-flip cases at deviation four are excluded')

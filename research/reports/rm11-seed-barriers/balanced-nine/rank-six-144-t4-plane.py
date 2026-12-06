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


from itertools import combinations,combinations_with_replacement
from functools import lru_cache
from runpy import run_path
Y=run_path(str(P/'rank-six-144-t4-scalar.py'))['roots'][0]
D={i for i,y in enumerate(Y) if y==-12}
L={i for i,y in enumerate(Y) if y!=-8}
o=min(D)
B=[0]
for step in (sorted(x^o for x in D),sorted(x^o for x in L),range(64)):
    for x in step:
        if x not in B:B.extend(y^x for y in B[:])
    if step!=range(64):assert len(B)==len(step)
G=tuple(Y[x^o] for x in B)
assert G==(-12,)*4+(-4,)*12+(-8,)*48
H=[]
# All maps of GF(2)^4 preserving the distinguished two-space.
for a in range(1,4):
 for b in range(1,4):
  if a==b:continue
  for c in range(4,16):
   S={0,a,b,a^b,c,a^c,b^c,a^b^c}
   for d in sorted(set(range(16))-S):
    M=[0,a,b,a^b,c,a^c,b^c,a^b^c]
    M += [x^d for x in M[:]]
    H.append(M)
assert len(H)==576
# With one point in each exterior coset, shear makes two of them zero.
# The sum of their internal labels is either in the marked plane or outside.
E3=[(16,32,48),(16,32,52)]
# With two points in each of two cosets, each pair can be given zero anchor.
E4=[];seen=set()
for a in range(1,16):
 for b in range(a,16):
  if (a,b) in seen:continue
  S={tuple(sorted((M[a],M[b]))) for M in H}
  seen|=S
  E4.append((16,16+a,32,32+b))
assert len(seen)==120
# With counts (1,1,3), the first two anchors are again zero.
# Translation along the marked plane, followed by shear renormalization,
# translates the internal labels of the third set by that translation.
E5=[];seen=set()
for J in combinations(range(16),3):
 if J in seen:continue
 L={tuple(sorted(M[x]^t for x in J)) for M in H for t in range(4)}
 seen|=L
 E5.append((16,32,*(48+x for x in J)))
assert len(seen)==560
assert list(map(len,(E3,E4,E5)))==[2,6,7]
# The (0,2,4) branch: normalize the pair and quadruple anchors independently.
from itertools import combinations_with_replacement
F=[];seen=set()
for a in range(1,16):
 for pqr in combinations(range(1,16),3):
  S=(0,*pqr)
  if (a,S) in seen:continue
  O={(M[a],tuple(sorted(M[x]^M[t] for x in S))) for M in H for t in S}
  seen|=O
  F.append((16,16+a,*(32+x for x in S)))
assert len(seen)==15*455
# The (2,2,2) branch: tag differences and total anchor up to anchor changes.
T=[];seen=set()
for a,b,c in combinations_with_replacement(range(1,16),3):
 L={0,1,2,3}
 for d in (a,b,c):L|={x^d for x in L}
 for s in range(16):
  if (a,b,c,s) in seen:continue
  for M in H:
   A=tuple(sorted((M[a],M[b],M[c])))
   seen|={(*A,M[s^x]) for x in L}
  T.append((16,16+a,32,32+b,48+s,48+(s^c)))
assert len(seen)==680*16

assert (len(F),len(T))==(29,27)
with TemporaryDirectory() as d:
    exe=str(Path(d)/'V')
    run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
         str(P/'rank-six-144-v-tag-orbits.cpp'),'-o',exe],check=True)
    Hists={}
    for m,A in ((28,E3+E4),(32,E3+E4+E5),(36,E3+E4+E5+F+T)):
        tags=''.join(str(sum(1<<i for i in z))+'\n' for z in A)
        out=run([exe,str(m-16),'-2',str((m-16)//3)],input=data([G])+tags,text=True,stdout=PIPE,
                check=True).stdout.splitlines()
        Hists[m]={ (p+q,f,t,w) for p,q,f,t,w,j in
                  [tuple(map(int,l.split())) for l in out if l[0].isdigit()] }
assert not Hists[28]
assert Hists[32] and all(e>=4 and (e!=4 or f>=5) and (e!=5 or f>=4) for e,f,t,w in Hists[32])
S=sorted(Hists[36])
assert len(S)==12
assert all(e>=4 and f>=3 and w>=32 for e,f,t,w in S)
@lru_cache(None)
def ok(f,T,d):
    for a in range(min(f[:2])+1):
        for b in range(min(f[0]-a,f[2])+1):
            for c in range(min(f[1]-a,f[2]-b)+1):
                x=f[0]-a-b;y=f[1]-a-c;z=f[2]-b-c
                q=12-T-a-b-c-x-y-z
                if q>=0 and a+b+c+2*(x+y+z)+3*q==d:
                    return True
    return False
checks=0
for (e1,f1,t1,w1),(e2,f2,t2,w2) in combinations_with_replacement(S,2):
    w=92-w1-w2
    for e in range(7,21-e1-e2):
        E=e1+e2+e
        for t in range(13-t1-t2):
            f=2*(w-28)+e-3*t
            if not 0<=f<=12-t:continue
            checks+=1
            assert not ok((f1,f2,f),t1+t2+t,20-E)
assert checks>0
print('All four-deletion cases at deviation four are excluded')

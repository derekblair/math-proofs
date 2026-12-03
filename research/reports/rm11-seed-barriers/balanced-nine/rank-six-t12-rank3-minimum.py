from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory
P=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    exe=str(Path(td)/'root')
    run(['c++','-O3','-std=c++20',str(P/'rank-six-t12-root.cpp'),'-o',exe],check=True)
    lines=check_output([exe,'4','3'],text=True).splitlines()
assert len(lines)==22
D=Counter()
for line in lines:
    Y=list(map(int,line.split()))
    A=[Y[i:i+8] for i in range(0,64,8)]
    G=[i for i,L in enumerate(A) if (L[0]+8)%3]
    assert len(G)==1 and Counter(A[G[0]])=={-12:4,-4:4}
    kinds=[]
    for p in range(1,8):
        C=Counter(y for x in range(1,8) if (p&x).bit_count()%2 for y in A[x^G[0]])
        kinds.append(tuple(sorted(C.items())))
    D[tuple(sorted(kinds))]+=1
assert D=={
 (((-8,24),(4,8)),)*4+(((-8,32),),)*3:14,
 (((-14,4),(-8,16),(-2,12)),)*6+(((-14,8),(-2,24)),):8,
}
M=defaultdict(set)
for A in product((-14,-6,2,10),repeat=4):
    y=sum(A)//4;k=sum(v in (-6,2) for v in A)
    if y not in (-14,-12,-8,-4,-2,4):continue
    v=tuple(sorted(abs(sum(a*(-1)**((b&j).bit_count()) for b,a in enumerate(A)))//4 for j in (1,2,3)))
    M[y,k].add(v)
for y in (-8,4):
    assert {k:v for (mu,k),v in M.items() if mu==y}=={
        0:{(6,6,6)},2:{(2,2,6)},3:{(2,2,2)}}
assert {k:v for (mu,k),v in M.items() if mu==-12}=={1:{(2,2,2)}}
assert {k:v for (mu,k),v in M.items() if mu==-4}=={
    1:{(2,2,10)},2:{(2,6,6)},3:{(2,2,6)},4:{(2,2,2)}}
for e in (4,5):
    candidates=[r for r in product((2,4),repeat=7) if sum(r)==4*e]
    assert candidates and all(4 in r for r in candidates)
assert {k:v for (mu,k),v in M.items() if mu==-14}=={0:{(0,0,0)}}
assert {k:v for (mu,k),v in M.items() if mu==-2}=={
    0:{(0,0,12)},2:{(0,4,8)},3:{(4,4,4)},4:{(0,0,4)}}
run(['python3',str(P/'rank-six-t8-rank3-inside.py')],check=True)
with TemporaryDirectory() as td:
    for name in ('incidence','rows'):
        exe=str(Path(td)/name)
        run(['c++','-O3','-std=c++20',str(P/f'rank-six-t12-rank3-mixed-{name}.cpp'),'-o',exe],check=True)
        run([exe],input='\n'.join(lines)+'\n' if name=='rows' else None,text=True,check=True)
print('All 22 roots need more than 16 lows; 14 flat roots excluded entirely, 8 mixed roots require m=24')

# The m=24 typed incidence replay restricts the required smallest row.
S=set()
for line in lines:
    Y=list(map(int,line.split()))
    o=next(i for i in range(8) if (Y[8*i]+8)%3)
    ps=[p for p in range(1,8)
        if all(y in ((-14,-2) if ((p&x).bit_count()%2) else (-8,))
               for x in range(1,8) for y in Y[8*(x^o):8*(x^o)+8])]
    if not ps:
        continue
    p,=ps
    C=[x for x in range(8) if not (p&x).bit_count()%2]
    H=[x for x in range(8) if (p&x).bit_count()%2]
    assert C[3]==C[1]^C[2] and all(x^z==H[0] for x,z in zip(C,H))
    S.add(tuple(y for x in C+H for y in Y[8*(x^o):8*(x^o)+8]))
assert len(S)==2
with TemporaryDirectory() as td:
    exe=str(Path(td)/'m24')
    run(['c++','-O3','-std=c++20',str(P/'rank-six-t12-rank3-mixed-m24-incidence.cpp'),'-o',exe],check=True)
    run([exe],check=True)
    run(['c++','-O3','-std=c++20',str(P/'rank-six-t12-r4-prefix.cpp'),'-o',exe],check=True)
    data=''.join(' '.join(map(str,s))+'\n' for s in sorted(S))
    out=run([exe,'16','-4','5'],input=data,text=True,stdout=-1,check=True).stdout.splitlines()
    assert out==['2 3 3 0 34 1152','root 1 row 1','2 3 3 0 34 1152','root 2 row 1','joined 2/2']
print('All four-flip roots at deviation twelve are excluded')

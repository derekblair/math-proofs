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

from itertools import combinations

# Expected census keyed by (flips, affine dimension): (low count, |Omega|): ordered mean profiles.
EXPECTED={
 (0,3):{(16,8):1,(20,8):1,(24,8):1,(28,8):1,(32,8):1,(36,8):1,
        (32,32):7,(36,32):7},
 (0,4):{(20,20):6,(24,20):6,(28,20):6,(32,32):24},
 (0,5):{(28,26):84,(32,32):16},(0,6):{},
 (1,3):{},(1,4):{(28,28):9},(1,5):{},(1,6):{},
 (2,3):{(24,24):3,(28,24):3,(32,24):3},(2,4):{},(2,5):{},
 (3,3):{},(3,4):{},(4,2):{},(4,3):{(40,40):1},
}
with TemporaryDirectory() as tmp:
    exes={}
    for k,fn in {
        'shapes':'144-t8-shapes','gram':'144-t8-gram','compress':'affine-compress-safe',
        'join':'144-t8-tag-join',
    }.items():
        exes[k]=str(Path(tmp)/k)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{fn}.cpp'),'-o',exes[k]],check=True)
    def call(which,*args,inp):
        return run([exes[which],*map(str,args)],input=inp,text=True,stdout=PIPE,
                   check=True).stdout
    def pure(Y):
        return any(all(Y[x]==-8 for x in range(64) if (x&a).bit_count()%2==p)
                   for a in range(1,64) for p in (0,1))
    for (w,r),sizes in EXPECTED.items():
        n=8-w
        basis=[0,*[1<<i for i in range(r)]]
        base=sum(1<<j for j in basis)
        tail=sorted(set(range(1<<r))-set(basis))
        shapes=call('shapes',1<<r,inp=''.join(
            f'{base+sum(1<<j for j in S)} 0\n' for S in combinations(tail,n-r-1)))
        bank=defaultdict(list)
        for line in call('gram',8,w,r,inp=shapes).splitlines():
            m,*Y=map(int,line.split())
            assert len(Y)==64
            bank[m,omega(Y)].append(Y)
        assert bank.keys()==sizes.keys() and all(q is None or len(bank[p])==q for p,q in sizes.items())
        print(w,r,'scalar',dict((p,len(A)) for p,A in bank.items()),flush=True)
        for (m,q),A in sorted(bank.items()):
            surplus=m-q
            if surplus<6 and all(map(pure,A)):
                print(w,r,m,q,'excluded by pure exterior hyperplane')
            elif w>=2 or (w,r,m,q) in ((0,4,28,20),(0,4,32,32),(0,5,28,26),(0,5,32,32),(1,4,28,28)):
                R=[align(list(map(int,line.split())),2) for line in
                   call('compress',inp=data(A)).splitlines()]
                k=2 if (r,m) in ((5,28),(4,32)) else 1
                assert len(R)==k
                lines=call('join',surplus,112-m//2-2*w,surplus//2,inp=data(R)).splitlines()
                assert lines==[*[f'root {i} joined 0' for i in range(1,k+1)],
                               f'joined 0/{k}']
                print(w,r,m,q,'excluded by exact join',k)
            else:
                print(w,r,m,q,'not replayed by this partial runner')

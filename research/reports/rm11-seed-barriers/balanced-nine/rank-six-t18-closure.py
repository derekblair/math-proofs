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

with TemporaryDirectory() as d:
    E={}
    for nam in ('t18-packed','t18-r4-orbit','t18-gram-modes','rank5-dense-split',
                'tight-dense-split','signed-shape-compress-general','lift-signed-shapes',
                'affine-compress-safe','t12-r4-prefix'):
        E[nam]=str(Path(d)/nam)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{nam}.cpp'),'-o',E[nam]],check=True)
    def call(nam,*args,inp=None):
        return run([E[nam],*map(str,args)],input=inp,text=True,stdout=PIPE,
                   check=True).stdout.splitlines()
    def block(nam,*args,inp=None):
        return run([E[nam],*map(str,args)],input=inp,text=True,stdout=PIPE,
                   check=True).stdout
    def check(lines,w,expected,already_aligned=False):
        X=defaultdict(list)
        for line in lines:
            y=tuple(map(int,line.split()))
            assert len(y)==64
            X[omega(y)].append(y if already_aligned else align(y,2))
        assert {n:len(A) for n,A in X.items()}==expected
        for n,A in X.items():
            b=18-n
            L=call('t12-r4-prefix',b,108-2*w,b//2,inp=data(A))
            assert L==[f'root {j} joined 0' for j in range(1,len(A)+1)]+[
                f'joined 0/{len(A)}']
        print('w',w,'exact joins:',expected,flush=True)
    R4={}
    for n in range(9,17):
        S=call('t18-packed',n,4)[1:]
        if S:R4[18-n]=tuple(int(l.split()[0]) for l in S)
    assert R4=={8:(16,),6:(12,),2:(4,16)}
    for w,expected in ((8,{16:2}),(6,{12:5}),(2,{})):
        check(call('t18-r4-orbit',w,4),w,expected,True)
    E5={0:{12:1,18:7},2:{10:1,16:15},3:{18:23},4:{14:10},
        5:{16:11},6:{12:5,18:21}}
    for w in range(10):
        n=18-w
        H=block('rank5-dense-split',n,9)
        S=block('signed-shape-compress-general',32,inp=H)
        G=block('t18-gram-modes',18,w,5,2,inp=S)
        check(call('affine-compress-safe',inp=G),w,E5.get(w,{}))
    for n in range(9,14):
        assert len(call('t18-packed',n,6))==1
    E6={0:{18:6},1:{17:3},2:{13:1,16:12},3:{15:1,18:10},
        4:{17:9}}
    for n in range(14,19):
        w=18-n
        k=n%2
        while 63*k*k<64*n-n*n:
            k+=2
        bmax=(n-k)//2
        H=''.join(block('tight-dense-split',n,b,18)
                  for b in (2,4,5,6,7) if b<=bmax)
        if n==18:
            assert len(H.splitlines())==1515073
        S=block('signed-shape-compress-general',64,inp=H)
        if n==18:
            assert len(S.splitlines())==21
        G=block('lift-signed-shapes',18,w,inp=S)
        check(call('affine-compress-safe',inp=G),w,E6[w])
print('Exact deviation-eighteen closure passed')

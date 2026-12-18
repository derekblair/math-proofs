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
    for nam in ('t14-root','t14-r4-orbit','t14-packed-forms','t14-gram-marked',
                't14-affine-compress','t12-r5-signed-pairs','t12-r4-prefix'):
        E[nam]=str(Path(d)/nam)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{nam}.cpp'),'-o',E[nam]],check=True)
    def call(nam,*args,inp=None):
        return run([E[nam],*map(str,args)],input=inp,text=True,stdout=PIPE,
                   check=True).stdout.splitlines()
    def check(nam,Y,b,w,v,*extra):
        lines=call(nam,b,w,*extra,inp=data(Y))
        a='joined' if w>=0 else 'row'
        assert lines==[f'root {i} {a} {z}' for i,z in enumerate(v,1)]+[
            f'joined {sum(v)}/{len(v)}']
    forms={}
    for n in range(7,15):
        for r in range(3,7):
            if r>=n or (1<<r)<n:continue
            L=call('t14-packed-forms',n,r)[1:]
            V=tuple(int(l.split()[0]) for l in L)
            if V:forms[14-n,r]=V
    assert forms=={(6,3):(8,),(6,4):(20,),(4,4):(16,),(4,5):(22,),
                   (3,4):(20,),(3,5):(20,),(2,4):(12,),(2,5):(12,18),
                   (2,6):(21,),(1,5):(16,22),(0,4):(20,),
                   (0,5):(14,20),(0,6):(14,17,20)}
    assert call('t14-root',6,3)==[]
    for w,n,tests in ((6,1,[(2,-1,0)]),(4,6,[(2,98,1),(6,96,3)]),
                      (3,4,[(2,-1,0)]),(2,1,[(6,-1,2),(10,-1,3)]),
                      (0,1,[(2,-1,0)])):
        Y=[tuple(map(int,l.split())) for l in call('t14-r4-orbit',w,4)]
        assert len(Y)==n
        for b,z,tags in tests:
            check('t12-r4-prefix',Y,b,z,[0]*n,tags)
    R={}
    for w,r,expected in ((4,5,24),(3,5,10),(2,5,10),(2,6,8),(1,5,17),(0,5,7),(0,6,2)):
        with Popen([E['t14-gram-marked'],'14',str(w),str(r)],stdout=PIPE) as root:
            L=run([E['t14-affine-compress']],stdin=root.stdout,stdout=PIPE,text=True,check=True).stdout
            assert root.wait()==0
        Y=[tuple(map(int,l.split())) for l in L.splitlines()]
        assert len(Y)==expected
        D=defaultdict(list)
        for y in Y:D[omega(y)].append(y)
        R[w,r]=D
    for w,o,n,b,z in ((4,22,24,0,96),(3,20,10,2,-1),(2,18,8,0,102),
                      (2,18,8,4,100),(2,12,2,6,-1),(1,22,16,0,102),
                      (1,16,1,2,-1),(0,20,6,2,-1),(0,14,1,4,-1)):
        Y=[align(y,1,True) for y in R[w,5][o]]
        assert len(Y)==n
        check('t12-r5-signed-pairs',Y,b,z,[0]*n)
    check('t12-r4-prefix',[align(y,2) for y in R[2,6][21]],1,-1,[0]*8,0)
    Y=[align(y,2) for y in R[2,5][12]]
    check('t12-r4-prefix',Y,10,-1,[0,0],2)
    check('t12-r4-prefix',Y,10,-1,[1,0],3)
    check('t12-r4-prefix',Y[:1],10,100,[0],4)
    check('t12-r4-prefix',[align(y,2) for y in R[1,5][16]],6,102,[0],3)
    check('t12-r4-prefix',[align(y,2) for y in R[0,5][14]],8,104,[0],4)
    assert set(R[0,6])=={20}
    check('t12-r4-prefix',[align(y,2) for y in R[0,6][20]],2,-1,[0,0],0)
print('Exact deviation-fourteen closure passed')

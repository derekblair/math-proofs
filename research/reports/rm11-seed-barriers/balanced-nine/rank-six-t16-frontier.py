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
    for nam in ('t16-root','t16-r4-orbit','t16-packed','t16-gram',
                't14-affine-compress','t12-r5-signed-pairs','t12-r4-prefix',
                't16-dense-split','signed-shape-compress','lift-signed-shapes',
                'affine-compress-safe','t16-r5-marked-pair'):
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
    for n in range(8,17):
        for r in range(3,7):
            if (1<<r)<n or (r==6 and n>14):continue
            L=call('t16-packed',n,r)[1:]
            V=tuple(int(l.split()[0]) for l in L)
            if V:forms[16-n,r]=V
    assert forms=={(8,3):(8,),(8,4):(20,),(6,4):(16,),(5,4):(20,),(5,5):(20,),
                   (4,4):(12,),(4,5):(12,18),(3,5):(16,),(2,4):(20,),
                   (2,5):(14,20),(2,6):(14,17,20),(1,5):(18,),
                   (0,4):(4,16),(0,5):(10,16)}
    Y=[list(map(int,l.split())) for l in call('t16-root',8,3)]
    assert len(Y)==1 and Y[0].count(-8)==56 and Y[0].count(8)==8
    from itertools import product
    for v in product((-14,-6,2,10),repeat=4):
        if sum(v)==32:
            assert sorted(v)==[2,10,10,10]
    run(['python3',str(P/'rank-six-t8-rank3-inside.py')],check=True)
    for w,n,tests in ((8,0,[]),(6,5,[(0,96,0),(4,94,2)]),(5,7,[(0,96,0)]),
                      (4,2,[(4,100,2),(8,98,4)]),(2,1,[(0,102,0)]),
                      (0,1,[(0,108,0),(4,106,2)])):
        Y=[tuple(map(int,l.split())) for l in call('t16-r4-orbit',w,4)]
        assert len(Y)==n
        for b,z,tags in tests:
            check('t12-r4-prefix',Y,b,z,[0]*n,tags)
    R={}
    for w,expected in ((5,13),(4,20),(3,8)):
        with Popen([E['t16-gram'],'16',str(w),'5'],stdout=PIPE) as root:
            L=run([E['t14-affine-compress']],stdin=root.stdout,stdout=PIPE,text=True,check=True).stdout
            assert root.wait()==0
        Y=[tuple(map(int,l.split())) for l in L.splitlines()]
        assert len(Y)==expected
        D=defaultdict(list)
        for y in Y:D[omega(y)].append(y)
        R[w]=D
    for w,o,n,b,z in ((5,20,13,0,96),(4,12,5,4,-1),(3,16,8,0,102),(3,16,8,4,100)):
        Y=[align(y,1,True) for y in R[w][o]]
        assert len(Y)==n
        check('t12-r5-signed-pairs',Y,b,z,[0]*n)
    check('t12-r5-signed-pairs',[align(y,1,True) for y in R[4][18]],2,-1,
          [0]*11+[1,1,0,0])
    check('t12-r4-prefix',[align(y,2) for y in R[4][18][11:13]],2,98,[0,0],1)
    check('t12-r4-prefix',[align(y,2) for y in R[4][12]],8,-1,[0,0,0,0,1],2)
    check('t12-r4-prefix',[align(y,2) for y in R[4][12][4:]],8,98,[0],4)
    def collapse(lines):
        C=call('affine-compress-safe',inp='\n'.join(lines)+'\n')
        X=defaultdict(list)
        for l in C:
            Y=tuple(map(int,l.split()))
            assert len(Y)==64
            X[omega(Y)].append(align(Y,2))
        return X
    def D(X,expected,tests):
        assert {o:len(L) for o,L in X.items()}==expected
        for o,b,z,tags in tests:
            check('t12-r4-prefix',X[o],b,z,[0]*len(X[o]),tags)
    for w in (0,1):
        with Popen([E['t16-gram'],'16',str(w),'5'],stdout=PIPE) as root:
            C=run([E['affine-compress-safe']],stdin=root.stdout,stdout=PIPE,text=True,check=True).stdout
            assert root.wait()==0
        X=collapse(C.splitlines())
        if not w:D(X,{16:3},[(16,0,108,0),(16,4,106,2)])
        else:D(X,{18:3},[(18,2,104,1)])
    D(collapse(call('t16-r5-marked-pair',2,5)),{14:3,20:50},
      [(20,0,102,0),(14,2,104,1),(14,6,102,3)])
    for n,bs in ((15,(2,4,5)),(16,(2,4,5,6))):
        L=[l for b in bs for l in call('t16-dense-split',n,b,20)]
        X=collapse(L)
        if n==15:D(X,{15:1},[(15,1,106,0),(15,5,104,2)])
        else:D(X,{16:2,19:1},[(16,0,108,0),(16,4,106,2),(19,1,106,0)])
    L=[l for b in (2,4,5) for l in call('t16-dense-split',14,b,20)]
    assert len(L)==3471
    L=call('signed-shape-compress',inp='\n'.join(L)+'\n')
    assert len(L)==4
    X=collapse(call('lift-signed-shapes',16,2,inp='\n'.join(L)+'\n'))
    D(X,{17:2,20:29},[(17,3,102,1),(20,0,102,0)])
print('Exact deviation-sixteen closure passed')

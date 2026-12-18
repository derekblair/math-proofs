"""Exact replay for the zero- through three-flip deviation-sixteen branches."""
from itertools import combinations_with_replacement,product
from subprocess import run,PIPE
from pathlib import Path
from collections import defaultdict,Counter
from tempfile import TemporaryDirectory
import os
P=Path(__file__).resolve().parent
ops=[]
def call(i,*args,inp=''):
    return run([ops[i],*map(str,args)],input=inp,text=True,stdout=PIPE,check=True).stdout
def data(rows):
    return ''.join(' '.join(map(str,Y))+'\n' for Y in rows)
def collapse(rows):
    return [tuple(map(int,l.split())) for l in call(0,inp=data(rows)).splitlines()]
def raw(j):
    return -8 if j==12 else 4 if j==14 else j
def best_align(Y):
    O={j for j,y in enumerate(Y) if (y+8)%3}
    D=[]
    for a in range(1,64):
        for c in range(a+1,64):
            if c>=(a^c):continue
            H=[0,a,c,a^c]
            for j in range(1,64):
                if j not in H:H.extend(x^j for x in H[:])
            D.append((sum(any(x in O for x in H[i:i+4]) for i in range(0,64,4)),tuple(Y[x] for x in H)))
    return min(D)[1]
def atlas(Y,b,cap,target):
    O={i for i,y in enumerate(Y) if (y+8)%3}
    H0=[{x for x in range(64) if (x&d).bit_count()%2==p}
        for d,p in product(range(1,64),range(2))]
    H0=[S for S in H0 if all(Y[x] in (-8,4) for x in S)]
    X={i for i,v in enumerate(Y) if v in (-8,4)}
    frames=[]
    for a in range(1,64):
        for c in range(a+1,64):
            if c>=(a^c):continue
            H=[0,a,c,a^c]
            for j in range(1,64):
                if j not in H:H.extend(x^j for x in H[:])
            root=tuple(Y[x] for x in H)
            first=sum(any(x in O for x in H[i:i+4]) for i in range(0,64,4))
            mask=sum(1<<i for i in range(16) if all(x not in O for x in H[4*i:4*i+4]))
            frames.append((H,root,first,mask))
    A=[Y];final=[]
    for e in range(0,cap+1):
        if e:
            C=set()
            for row in A:
                for j,v in enumerate(row):
                    if v not in (-8,4):continue
                    W=list(row);W[j]=12 if v==-8 else 14;C.add(tuple(W))
            A=collapse(sorted(C))
        valid=[]
        for row in A:
            assert tuple(map(raw,row))==Y
            T={j for j,u in enumerate(row) if u!=Y[j]}
            assert len(T)==e and T<=X
            if all((c:=len(S&T))>=2 and c%2==0 for S in H0):valid.append(T)
        final.extend(valid)
        pass
    bank=defaultdict(set)
    for ix,T in enumerate(final):
        H,Z,s,marker,tag=min(
            ((H,Z,f,mask,
              sum(1<<j for j,x in enumerate(H) if x in T))
             for H,Z,f,mask in frames),
            key=lambda p:(p[2]+sum(bool(p[4]>>(4*i)&15) for i in range(16) if p[3]>>i&1),
                          p[2],p[1],p[4]))
        for L in call(2,b,-3,cap,inp=data([Z])+f'{tag}\n').splitlines():
            if not L:continue
            assert len(L)==64
            S=[0]*64
            for j,ch in enumerate(L):S[H[j]]=int(ch,16)
            assert {i for i in X if S[i]==2}==T
            F=sum(S[i]==6 for i in O);N=sum(S[i]==10 for i in O)
            weight=sum(x*x for x in S)
            assert weight%128==0
            cls=(len(T),F,N,weight//64)
            bank[cls].add(''.join(format(x,'x') for x in S))
        pass

    D=sum(v in (-4,0) for v in Y)
    R=[]
    for L in combinations_with_replacement(sorted(bank),3):
        e,F,T,W=map(sum,zip(*L))
        if e>b or W!=target:continue
        n=D-T
        for a in range(n+1):
            c=F-2*a;d=n-a-c
            if c>=0 and d>=0 and a+2*c+3*d==b-e:
                R.append(L);break
    return bank,R

def oriented(Y,b,bank,R):
    if not R:return []
    G=call(1,inp=data([Y])).splitlines()
    wanted=sorted({x for L in R for x in L})
    inp=data([Y])+f'{b}\n'+'\n'.join(G)+f'\n{len(wanted)}\n'
    for v in wanted:inp+=data([(*v,len(bank[v]))])+'\n'.join(sorted(bank[v]))+'\n'
    inp+=f'{len(R)}\n'+data((*a,*c,*d) for a,c,d in R)
    return call(3,inp=inp).splitlines()

def pure_planes(Y):
    return sum(all(Y[x] in (-8,4) for x in range(64) if (a&x).bit_count()%2==p)
               for a,p in product(range(1,64),range(2)))

EXPECTED={
 (0,4):{(16,16),(20,16),(24,16)},
 (0,5):{(16,16),(20,16),(24,16),(24,22)},
 (0,6):{(16,16),(20,16),(20,19),(24,16),(24,19),(24,22),(28,16)},
 (1,4):set(),(1,5):{(24,24)},(1,6):{(16,15),(20,15),(24,15),(24,24)},
 (2,4):{(20,20),(24,20),(28,20)},
 (2,5):{(16,14),(20,14),(20,20),(24,14),(24,20),(28,14),(28,20)},
 (2,6):{(20,20)},
 (3,4):set(),(3,5):{(16,16),(20,16)},(3,6):set(),
}
def scalar_triples(B,b,h,wgoal):
    R=[]
    for L in combinations_with_replacement(sorted(B),3):
        e,f,t,W=map(sum,zip(*L))
        if e>b or W!=wgoal:continue
        n=h-t
        for a in range(n+1):
            z=f-2*a;c=n-a-z
            if z>=0 and c>=0 and a+2*z+3*c==b-e:
                R.append(L);break
    return R
def ruled_out_large(Y,b,small,R,cap,wgoal):
    q=sum((u+8)%3!=0 for u in Y)
    h=sum(u in (-4,0) for u in Y)
    big=set(small)
    for e in range(cap+1,b//2+1):
        for t in range(h+1):
            for F in range(h-t+1):
                n=64-q+3*t+F-e
                if n%4==0 and e+F//2<=b:big.add((e,F,t,n//2))
    assert scalar_triples(big,b,h,wgoal)==R

with TemporaryDirectory() as d:
    for n in ('affine-compress-safe','144-t12-aut-generators','144-t12-row-dump',
              '144-t12-oriented-join','144-t8-shapes','144-gram-phase-fast','144-t8-tag-join',
              '144-t16-mixed-oriented-join'):
        exe=str(Path(d)/n);ops.append(exe)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{n}.cpp'),'-o',exe],check=True)
    for (w,r),wanted in EXPECTED.items():
        B={sum(1<<j for j in (0,*[1<<i for i in range(r)]))}
        for n in range(r+2,17-w):
            A={S|1<<i for S in B for i in range(1<<r) if not(S>>i&1)}
            B={int(l.split()[0]) for l in call(4,1<<r,inp=data((s,0) for s in sorted(A))).splitlines()}
            assert all(s.bit_count()==n for s in B)
        scalar=defaultdict(list)
        for l in call(5,16,w,r,inp=data((s,0) for s in sorted(B))).splitlines():
            m,*Y=map(int,l.split());assert len(Y)==64
            scalar[m,sum((y+8)%3!=0 for y in Y)].append(Y)
        assert scalar.keys()==wanted,(w,r,scalar.keys())
        for (m,q),rows in sorted(scalar.items()):
            b=m-q;weight=116-m//2-2*w
            for Y in collapse(rows):
                ph=pure_planes(Y)
                if (ph and b<6) or (w==0 and r==4 and ph==3 and b<=8):
                    print(w,r,m,q,'pure plane obstruction',flush=True)
                    continue
                if w==2 and r==5 and q==14 and m in (20,24):
                    # Every row needs >=2 tags on the pure plane. If b=6,
                    # all use exactly two; if b=10, some row uses at most 3.
                    assert ph==1
                    Z,R=atlas(Y,b,b//3,weight)
                    if b==6:assert not Z
                    else:
                        assert all(e==3 and f>=3 for e,f,t,W in Z)
                        # This gives E>=9, leaving <=1 interior low,
                        # incompatible with even one required three-six row.
                        assert b==10 and Z
                    print(w,r,m,q,'small-row budget obstruction',flush=True)
                    continue
                if b>=5 and all(y in (-12,-8,-4,0,4,8) for y in Y):
                    cap=min(b//2,4)
                    Z,R=atlas(Y,b,cap,weight)
                    if cap<b//2:
                        ruled_out_large(Y,b,Z,R,cap,weight)
                    V=oriented(Y,b,Z,R)
                    assert len(V)==len(R) and all(x.endswith('survivors 0') for x in V)
                    print(w,r,m,q,'pure oriented replay',len(Z),len(R),flush=True)
                    continue
                if (w,r,m,q)==(0,5,24,16):
                    assert b==8 and any(y==-2 for y in Y)
                    from sys import executable
                    t=run([executable,str(P/'rank-six-144-t16-mixed-replay.py'),
                           str(b),str(weight),str(b//2),ops[0],ops[1],ops[2],ops[7]],
                          input=data([Y]),text=True,stdout=PIPE,check=True).stdout
                    assert 'survivors 0' in t
                    print(w,r,m,q,'mixed oriented replay',flush=True)
                    continue
                assert b<=4
                assert call(6,b,weight,b//2,inp=data([best_align(Y)])).splitlines()==[
                    'root 1 joined 0','joined 0/1'],(w,r,m,q)
                print(w,r,m,q,'exact signed join',flush=True)

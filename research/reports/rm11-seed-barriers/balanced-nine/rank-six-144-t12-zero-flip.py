"""Exact replay for the zero-flip deviation-twelve branches."""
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
 4:{(16,12):1,(20,12):1,(24,12):1,(28,12):1,(24,24):1,(28,24):1,(32,24):1},
 5:{(16,12):1,(20,12):1,(24,12):1,(28,12):1,(20,18):1,(24,18):1,(28,18):1,
    (24,24):6,(28,24):2,(32,30):1},
 6:{(24,21):1,(24,24):1,(28,21):1},
}
with TemporaryDirectory() as d:
    for n in ('affine-compress-safe','144-t12-aut-generators','144-t12-row-dump',
              '144-t12-oriented-join','144-t8-shapes','144-gram-shift-fast','144-t8-tag-join'):
        exe=str(Path(d)/n);ops.append(exe)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{n}.cpp'),'-o',exe],check=True)
    for r,wanted in EXPECTED.items():
        B={sum(1<<j for j in (0,*[1<<i for i in range(r)]))}
        for n in range(r+2,13):
            A={S|1<<i for S in B for i in range(1<<r) if not(S>>i&1)}
            B={int(l.split()[0]) for l in call(4,1<<r,inp=data((s,0) for s in sorted(A))).splitlines()}
            assert all(s.bit_count()==n for s in B)
        scalar=defaultdict(list)
        for l in call(5,12,0,r,inp=data((s,0) for s in sorted(B))).splitlines():
            m,*Y=map(int,l.split())
            scalar[m,sum((y+8)%3!=0 for y in Y)].append(Y)
        A={a:collapse(L) for a,L in scalar.items()}
        assert {a:len(L) for a,L in A.items()}==wanted
        for (m,q),roots in sorted(A.items()):
            b=m-q;weight=114-m//2
            for Y in roots:
                ph=pure_planes(Y)
                if (ph and b<6) or (r==4 and q==12 and ph==3 and b<9):
                    print(r,m,q,'pure exterior hyperplane obstruction',flush=True)
                    continue
                if r==5 and (m,q) in ((20,12),(24,12)):
                    assert ph==1
                    cap=b//3
                    Z,R=atlas(Y,b,cap,weight)
                    assert not Z and not R
                    print(r,m,q,'no small tagged row',flush=True)
                    continue
                if r==5 and (m,q)==(24,18):
                    assert ph>=1 and b==6
                    Z,R=atlas(Y,b,2,weight)
                    assert not R
                    print(r,m,q,'no compatible 2-tag row profile',flush=True)
                    continue
                if r==5 and (m,q)==(28,12):
                    Z,R=atlas(Y,b,5,weight)
                    assert Z and not R and min(e for e,f,t,w in Z)==5
                    assert min(f for e,f,t,w in Z)>=1
                    assert b-3*5==1
                    print(r,m,q,'exterior and six-magnitude budgets conflict',flush=True)
                    continue
                if r==4 and (m,q)==(24,12):
                    assert ph==3
                    Z,R=atlas(Y,b,4,weight)
                    assert not R and Z and all(e==4 for e,f,t,w in Z)
                    print(r,m,q,'six-magnitude budget or weight conflict',flush=True)
                    continue
                if r==6 and (m,q)==(28,21):
                    Z,R=atlas(Y,b,b//2,weight)
                    assert len(Z)==13 and not R
                    print(r,m,q,'no compatible scalar triples',flush=True)
                    continue
                if (r,m,q) in ((4,28,12),(4,32,24),(5,28,18)):
                    cap={(4,28,12):6,(4,32,24):4,(5,28,18):5}[r,m,q]
                    Z,R=atlas(Y,b,cap,weight)
                    if (r,m,q)==(4,28,12):
                        # Minimum four exterior tags per row from the atlas
                        # through six. If a row has >6, two are small and the
                        # only candidate is (4,4,7) or (4,4,8).
                        small=[z for z in Z if z[0]==4]
                        assert all(e>=4 for e,f,t,w in Z)
                        for u,v in combinations_with_replacement(small,2):
                            for e in (7,8):
                                left=b-u[0]-v[0]-e
                                F=u[1]+v[1];T=u[2]+v[2]
                                if left<0 or F>2*left:continue
                                # At most one interior surplus remains.
                                if left==0:assert F==0
                                for af in range(13-T):
                                    finalF=F+af
                                    if finalF!=2*left:continue
                                    tf=12-left-T
                                    if not 0<=tf<=12-af:continue
                                    z=60+3*tf+af-e
                                    if z%4 or z//2+u[3]+v[3]!=weight:continue
                                    raise AssertionError((u,v,e,af,tf,z))
                    V=oriented(Y,b,Z,R)
                    assert len(V)=={(4,28,12):3,(4,32,24):3,(5,28,18):11}[r,m,q]
                    assert all(x.endswith('survivors 0') for x in V)
                    print(r,m,q,'excluded by exact orientation join',V,flush=True)
                    continue
                assert b<=4 or (r,m,q)==(6,24,21)
                assert call(6,b,weight,b//2,inp=data([best_align(Y)])).splitlines()==[
                    'root 1 joined 0','joined 0/1']
                print(r,m,q,'exact signed join',flush=True)

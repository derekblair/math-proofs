"""Solver-free replay for distance 148 with nonconstant fiber parity."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
import json,runpy
root=Path(__file__).resolve().parent
R=runpy.run_path(str(root/'rank-four-twenty-four-defect-screen.py'))
A,Z,q,tf=R['A'],R['Z'],R['q'],R['transform']
SURVIVOR=(3,4,9)


def symmetries():
    out=[]
    def gen(S):
        if len(S)==16:
            out.append(tuple(S))
            return
        for x in range(1,16):
            if x in S:continue
            T=S+[z^x for z in S]
            if all(q(z)==q(i) for i,z in enumerate(T)):gen(T)
    gen([0])
    assert len(out)==120
    return out


@lru_cache(None)
def bank(T):
    rows=set()
    coord=Z+T
    for v in product((-1,0,1),repeat=len(coord)):
        s=[0]*16
        for a,x in zip(coord,v):s[a]=x
        u=tuple((j+1)%3-1 for j in tf(s))
        w=sum(j!=0 for j in u)
        if w not in (0,2,4,6,8,10,12,9,15):continue
        J=tf(u)
        assert all(J[a]%3==0 for a in A if a not in T)
        lab=w%2+sum((v!=0)<<i for i,v in enumerate(v[-len(T):],1))
        rows.add((w,J,lab))
    return rows


def case1():
    G=symmetries()
    count=0
    for n in range(1,4):
        seen=set()
        for T in combinations(A,n):
            if T in seen:continue
            seen.update(tuple(sorted(g[x] for x in T)) for g in G)
            X={tuple(j*j for j in J)+(w,w%2,1) for w,J,_ in bank(T)}
            for ks in product(range(2,7),repeat=n):
                m=sum(ks)
                if m>6:continue
                h0=24-2*m
                for zs in product(range(2,h0-9,2),repeat=6):
                    if sum(zs)!=h0:continue
                    E=[0]*16
                    for a,z in zip(Z,zs):E[a]=64-4*z
                    for a in A:E[a]=144-8*(ks[T.index(a)] if a in T else 0)
                    if T==SURVIVOR and ks==(2,2,2) and zs==(2,)*6:continue
                    count+=1
                    yield 'energy',T,X,tuple(E)+(108,8,15)
    assert count==285


def phase_spaces():
    S={frozenset({0})}
    for _ in range(4):S|={x|{a^i for a in x} for x in list(S) for i in range(16)}
    S={s for s in S if all(any(x>>j&1 for x in s) for j in range(4))}
    assert len(S)==26
    return S


def phase_case(s,rows):
    n=16//len(s)
    m=tuple((n if i in s else 0)-(i==0) for i in range(16))
    X={tuple(j*j for j in J)+(w,)+tuple(int(i==lab) for i in range(16))
       for w,J,lab in rows if m[lab]}
    E=tuple(128 if a in SURVIVOR else 144 if a in A else 56 for a in range(16))
    return X,E+(108,)+m


def case2():
    rows=bank(SURVIVOR)
    for s in sorted(phase_spaces(),key=lambda x:(len(x),sorted(x))):
        if s in ({0,15},{0,3,12,15},{0,5,10,15},{0,6,9,15}):continue
        X,E=phase_case(s,rows)
        yield 'phase',tuple(sorted(s)),X,E


def case3():
    rows=bank(SURVIVOR)
    X={tuple(j*j for j in J)+(w,int(lab==15),1)+
       tuple(int(lab==side and abs(J[i])==mag)
             for i in SURVIVOR for side,mag in ((0,6),(15,5),(15,7),(15,11)))
       for w,J,lab in rows if lab in (0,15)}
    E=tuple(128 if a in SURVIVOR else 144 if a in A else 56 for a in range(16))+(108,8,15)
    for prof in product(((0,3,1,0),(0,0,0,1),(2,2,0,0)),repeat=3):
        yield 'profiles',(),X,E+tuple(x for p in prof for x in p)


def case4():
    def col(ell):
        P=set()
        for sig in product((-12,12),repeat=14):
            J=tf((4,-4)+sig)
            if J[0] or any(x%16 or abs(x)>256 or ((x//16)&1)!=((ell&z).bit_count()&1)
                          for z,x in enumerate(J)):continue
            X=Counter((z&1,(z&ell).bit_count()&1,abs(J[z]//16)) for z in range(1,16))
            P.add(tuple(sorted(X.items())))
        return P
    P={p:col(p) for p in (1,2)}
    assert [len(P[i]) for i in (1,2)]==[3,6]
    keys=sorted({k for ps in P.values() for p in ps for k,n in p})
    for ss in ((0,3,12,15),(0,5,10,15),(0,6,9,15)):
        typ=[1 if all((l&1)==(l>>i&1) for l in ss) else 2 for i in (1,2,3)]
        X=set()
        for w,J,lab in bank(SURVIVOR):
            if lab not in ss:continue
            v=[(lab>>i&1,lab&1,abs(J[a])) for i,a in enumerate(SURVIVOR,1)]
            if any(t not in keys for t in v):continue
            X.add(tuple(b*b for b in J)+(w,)+tuple(int(lab==i) for i in ss)+
                  tuple(int(k==t) for t in v for k in keys))
        E=tuple(128 if a in SURVIVOR else 144 if a in A else 56 for a in range(16))+(108,3,4,4,4)
        for frames in product(*(sorted(P[i]) for i in typ)):
            yield 'independent',ss,X,E+tuple(dict(g).get(k,0) for g in frames for k in keys)


def linear_cases():
    yield from case1()
    yield from case2()
    yield from case3()
    yield from case4()


def verify():
    d=json.loads((root/'rank-four-distance148-odd-certs.json').read_text())
    packs={(tag,tuple(T)):Y for tag,T,Y in d}
    checked={}
    count=Counter()
    for tag,T,bank,rhs in linear_cases():
        key=tag,T
        pack=packs[key]
        if key not in checked:
            assert pack
            for y in pack:
                assert len({i for i,_ in y})==len(y)
                assert all(0<=i<len(rhs) for i,_ in y)
                assert all(sum(row[i]*x for i,x in y)>=0 for row in bank)
            checked[key]=bank
        assert bank==checked[key]
        assert any(sum(rhs[i]*x for i,x in y)<0 for y in pack)
        count[tag]+=1
    assert set(checked)==set(packs)
    assert count==Counter(energy=285,phase=22,profiles=27,independent=324),count
    print('exact separators:',dict(count))

if __name__=='__main__':
    verify()

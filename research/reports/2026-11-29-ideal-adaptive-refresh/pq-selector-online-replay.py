"""Independent exact replay for ideal online selector/state density recurrence."""
from fractions import Fraction as F
from random import Random


def adapt(seed,L,H):
    d=3;q=1<<d
    rng=Random(seed)
    subspaces=tuple((0,a) for a in rng.sample(range(1,q),5))
    channels,tests={},{}
    def choices(prefix):
        if prefix not in channels:channels[prefix]=tuple(rng.randrange(3) for _ in subspaces)
        return channels[prefix]
    def local(prefix,z):
        if (prefix,z) not in tests:
            tests[prefix,z]=[rng.randrange(L) for _ in range(q)]
        return tests[prefix,z]
    def norm(terminal,live):
        A=F(0); B=F(0)
        for e in terminal.values():
            p,v=e; A+=v*v/p
        for p,v in live.values():
            m=sum(v)/p
            A+=p*m*m
            B+=p*sum((q*x/p-m)**2 for x in v)/q
        return A,B
    U=F(1,q)
    live={}
    t0=local((),None)
    for c in set(t0):
        v=[U if x==c else F(0) for x in t0]
        live[(c,)]=(sum(v),v)
    ended={}
    K=4
    assert norm(ended,live)[0]==1
    for e in range(H):
        A,B=norm(ended,live)
        assert B<=4*(L-1)*A
        work={}
        beta=F(0); prev_abort=sum(p for p,x in ended.values())
        for prefix,(pv,P) in live.items():
            ch=choices(prefix)
            by={}
            for j,z in enumerate(ch):by.setdefault(z,[]).append(j)
            value=F(0)
            for z,J in by.items():
                label=F(len(J),len(subspaces))
                pad=[F(0)]*q
                for j in J:
                    for s in subspaces[j]:pad[s]+=F(1,2*len(J))
                lam=max(abs(sum((-1)**((a&s).bit_count()%2)*w
                                for s,w in enumerate(pad))) for a in range(1,q))
                value+=label*lam*lam
                T=[sum(P[x^s]*pad[s]*label for s in range(q)) for x in range(q)]
                cells=local(prefix,z)
                for c in set(cells):
                    u=F(cells.count(c),q)
                    idx=prefix+((z,c),)
                    v=[w if c==C else F(0) for w,C in zip(T,cells)]
                    if u<K*lam*lam: ended[idx]=(pv*label*u,sum(v))
                    else:work[idx]=(pv*label*u,v)
            beta=max(beta,value)
        live=work
        AA,BB=norm(ended,live)
        assert AA<=A+beta*B
        assert BB<=4*(L-1)*AA
        assert sum(p for p,x in ended.values())-prev_abort<=K*L*beta
        assert sum(p for p,x in ended.values())+sum(p for p,x in live.values())==1


for seed in range(75):
    for L in (2,3):
        adapt(seed,L,4)
print('150 exact synthetic online policies; likelihood and stop inequalities checked')

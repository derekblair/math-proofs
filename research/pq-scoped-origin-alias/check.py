from collections import Counter
from itertools import combinations, product
from fractions import Fraction

def pair_hist(x,y,opening,real,q=3):
    m=max(x,y)+1
    counts=Counter()
    for rf in product(range(q),repeat=m):
        for r1,r2 in product(range(q),repeat=2):
            key1=rf[x] if real or opening else r1
            key2=rf[y] if real else r2
            counts[key1,key2]+=1
    return counts

def graph_control():
    n=4
    poss=list(combinations(range(n),2))
    hosts=list(product(range(3),repeat=n))
    fixed={}
    for x,y,opening,real in product(range(3),range(3),range(2),range(2)):
        fixed[x,y,opening,real]=pair_hist(x,y,opening,real)
    cases=0
    for G in range(1<<len(poss)):
        edges=[e for j,e in enumerate(poss) if (G>>j)&1]
        for labs in hosts:
            proper=all(labs[i]!=labs[j] for i,j in edges)
            ok=True
            for i,j in edges:
                for opening in range(2):
                    real=fixed[labs[i],labs[j],opening,True]
                    fake=fixed[labs[i],labs[j],opening,False]
                    if real!=fake:
                        ok=False
                        eq=lambda h:Fraction(sum(v for (a,b),v in h.items() if a==b),sum(h.values()))
                        assert eq(real)-eq(fake)==Fraction(2,3)
            assert proper==ok
            cases+=1
    C5=[(j,(j+1)%5) for j in range(5)]
    assert not any(all(lab[i]!=lab[j] for i,j in C5) for lab in product(range(2),repeat=5))
    assert all((0,1,0,1,2)[i]!=(0,1,0,1,2)[j] for i,j in C5)
    return cases

def adaptive_control():
    # Three semantic contexts with distinct labels. In each of two rounds, the
    # request type/index may depend on every earlier returned value; repeated
    # same-context Open permitted, Test+same-context Open/second Test rejected.
    answers=range(2)
    policies=product(range(6),repeat=3)
    cases=0
    for a0,a1,a2 in policies:
        hist=[Counter(),Counter()]
        for b,rf,r in product(range(2),product(answers,repeat=3),product(answers,repeat=2)):
            queried={}
            log=[]
            prev=0
            for j in range(2):
                ask=a0 if j==0 else (a1,a2)[prev]
                ctx,cmd=divmod(ask,2) # cmd 0=open, 1=test
                if ctx in queried and (cmd or queried[ctx]):
                    log+=[(ask,"reject")]
                    break
                queried[ctx]=cmd
                prev=rf[ctx] if not cmd or b else r[j]
                log+=[(ask,prev)]
            hist[b][tuple(log)]+=1
        assert hist[0]==hist[1],(a0,a1,a2,hist)
        cases+=1
    return cases

def scoped_known_vectors():
    # Projection from an independent ideal table also models equal repeated Opens.
    shared,baseline=33792,69632
    auth=3309+32
    assert (shared+auth,baseline+auth,baseline-shared)==(37133,72973,35840)
    assert 64*(1088+6*32)+auth==85261
    assert 64*(1088+6*32+auth)==295744
    # Deterministically typed semantic tuple; examples where raw concatenation fails.
    assert b"a"+b"bc"==b"ab"+b"c"
    def encode(xs):
        return b"".join(len(x).to_bytes(2,"big")+x for x in xs)
    xs=[b"",b"a",b"ab",b"bc",b"c",b"abc",bytes([0])]
    assert len({encode(z) for z in product(xs,repeat=3)})==len(xs)**3

if __name__=="__main__":
    print("all four-context graph/label cases:",graph_control())
    print("all two-round answer-sensitive test/open policies:",adaptive_control())
    scoped_known_vectors()
    print("PASS ideal alias coloring, collision gap, canonical parsing and wire accounting")

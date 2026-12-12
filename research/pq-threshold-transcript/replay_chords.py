#!/usr/bin/env python3
"""Independent exact synthetic checks for the off-forest extension."""
from random import Random
from chord_forest import ChordAudit
from batch_forest import literal

def main():
    rng=Random(250517)
    count=good=profiles=off=0
    for p in (5,7,11):
        site=list(range(1,min(7,p)))
        for k in range(2,min(5,len(site))+1):
            for n in range(2,11):
                for t in range(7):
                    p0=rng.sample(range(n),n)
                    opts=range(len(site))
                    def draw():
                        return set(rng.sample(opts,rng.randrange(3 if t%2 else 2)))
                    D=[draw() for _ in range(n)]
                    E=[(p0[v],p0[rng.randrange(v)],draw()) for v in range(1,n) if rng.randrange(4)]
                    A=ChordAudit(k,p,site,D,E)
                    all_sites=[(u,None,i) for u in range(n) for i in opts]
                    all_sites +=[(u,v,i) for u in range(n) for v in range(n) if u!=v for i in opts]
                    for q in range(12):
                        marks=[rng.choice(all_sites) for _ in range(q)]
                        x=A.query_chords(marks); y=literal(k,p,site,D,E,marks)
                        assert x==y,(k,p,n,D,E,marks,x,y)
                        off+=any(v is not None and frozenset((u,v)) not in A.E for u,v,i in marks)
                        good+=x;count+=1
                    profiles+=1
    print(profiles,'baseline profiles;',count,'batch checks,',off,'with off-forest pairs,',good,'jointly feasible')
    n=2048; k=2; p=7; site=[1,2,3]
    F=[(i-1,i,{0} if i!=n//2 else set()) for i in range(1,n)]
    A=ChordAudit(k,p,site,[set() for i in range(n)],F)
    assert A.private
    M=[(i,None,i>=n//2) for i in range(n)]
    assert A.query_chords(M) and A.last_core==0
    assert not A.query_chords(M+[(0,n-1,1)]) and A.last_core==2
    assert A.query_chords(M+[(0,n//2-1,1)]) and A.last_core==2
    # Baseline is disconnected: a pair can now bridge distinct components.
    B=ChordAudit(k,p,site,[set() for i in range(n)],[(u,v,Z) for u,v,Z in F if v!=n//2])
    assert not B.query_chords(M+[(0,n-1,1)]) and B.last_core==2
    print('four 2048-epoch controls, with at most two core epochs')
if __name__=='__main__':main()

#!/usr/bin/env python3
"""Literal staged-probe replay for edited ternary addition with exclusions.

This finite checker uses exact sparse row/column dictionaries for counts.
It does not implement the asymptotic lopsided matrix multiplication oracle.
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random

def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def neg(a):return tuple(-x%3 for x in a)
def sub(a,b):return add(a,neg(b))
def proj(a):return tuple(x%3 for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))%3
def T(a,b):return tuple(3 if x==y==0 else (x+y)%3 for x,y in zip(a,b))
def literal(A,B,C):
    D=set(C)
    return {(a,b,T(a,b)) for a in A for b in B if T(a,b) in D}
def all_arithmetic(A,B,C):
    PC=defaultdict(list)
    for c in C:PC[proj(c)].append(c)
    return {(a,b,c) for a in A for b in B for c in PC[add(a,b)]}

def enum_defects(A,B,C):
    """Return deduplicated exclusions and counters for each selected pair join."""
    A,B,C=tuple(map(lambda u:sorted(set(u)),(A,B,C)))
    if not (A and B and C):return set(),Counter(),0,0
    d=len(A[0]); SA=set(A);SB=set(B)
    F=set(); branches=Counter(); E=0; hits=0
    for j in range(d):
        As=[tuple(a for a in A if a[j]==z) for z in range(3)]
        Bs=[tuple(b for b in B if b[j]==z) for z in range(3)]
        Cs=[tuple(c for c in C if c[j]==z) for z in range(4)]
        for u,v,w in ((0,0,0),(1,2,3),(2,1,3)):
            aa,bb,cc=As[u],Bs[v],Cs[w]
            sizes=[len(aa)*len(bb),len(aa)*len(cc),len(bb)*len(cc)]
            order=min(range(3),key=lambda i:sizes[i])
            E+=sizes[order]
            branches[order]+=1
            if not sizes[order]:continue
            if order==0:
                pc=defaultdict(list)
                for c in cc:pc[proj(c)].append(c)
                for a in aa:
                    for b in bb:
                        for c in pc.get(add(a,b),()):
                            hits+=1
                            F.add((a,b,c))
            elif order==1:
                for a in aa:
                    for c in cc:
                        b=sub(proj(c),a)
                        if b in SB:
                            assert b[j]==v
                            hits+=1;F.add((a,b,c))
            else:
                for b in bb:
                    for c in cc:
                        a=sub(proj(c),b)
                        if a in SA:
                            assert a[j]==u
                            hits+=1;F.add((a,b,c))
    assert hits<=d*len(F)
    assert all(add(a,b)==proj(c) and T(a,b)!=c for a,b,c in F)
    return F,branches,E,hits

def stage(A,B,C,F,sigma=2,controls=False,budget=0,valid=None):
    A,B,C=tuple(map(lambda u:sorted(set(u)),(A,B,C)))
    stats=Counter()
    assert not F or valid is None
    if valid is None:valid=lambda a,b,c:(a,b,c) not in F
    if not (A and B and C):return False,stats
    d=len(A[0]); n=max(len(A),len(B),len(C),2)
    vectors=list(product(range(3),repeat=d))
    domain=set(C); AA=set(A);BB=set(B)
    assert all(a in AA and b in BB and c in domain and add(a,b)==proj(c) for a,b,c in F)
    def H(v,rows):return tuple(dot(t,v) for t in rows)
    k=0
    while 3**k*sigma<n:k+=1
    q=0
    while 3**q<2*sigma**2:q+=1

    # Initial label rows: direct literal analog of the cyclotomic convolution.
    def global_count(rows):
        aa=Counter(H(a,rows) for a in A)
        bb=Counter(H(b,rows) for b in B)
        return sum(wa*bb[sub(H(proj(c),rows),ra)]
                   for c in C for ra,wa in aa.items())
    split=[]
    for i in range(k):
        split.append(min(vectors,key=lambda t:global_count(split+[t])))
    stats["projected_aliases"]=len(C)-len({proj(c) for c in C})

    def blocks(X):
        D=defaultdict(list)
        for x in X:D[H(x,split)].append(x)
        rows=[]; indices={}; by_label=defaultdict(list)
        for label,elems in sorted(D.items()):
            for i in range(0,len(elems),sigma):
                ids=len(rows)
                S=elems[i:i+sigma]
                rows.append((label,S))
                by_label[label].append(ids)
                for x in S:indices[x]=ids
        return rows,indices,by_label
    BA,ia,LA=blocks(A)
    BB0,ib,LB=blocks(B)
    probes=[(c,i,j) for c in C for i,(label,_) in enumerate(BA)
            for j in LB.get(sub(H(proj(c),split),label),())]
    assert len(set(probes))==len(probes)
    forbidden=Counter((c,ia[a],ib[b]) for a,b,c in F)
    assert set(forbidden)<=set(probes)
    using=probes
    if controls:
        full=all_arithmetic(A,B,C)-set(F)
        allowed=Counter((c,ia[a],ib[b]) for a,b,c in full if valid(a,b,c))
        true=Counter((c,ia[a],ib[b]) for a,b,c in full)
        excluded=len(full)-sum(allowed.values())
        assert all(true[p]+forbidden[p]<=sigma**2 for p in probes)
        # F need not be all local defects in the abstract excluded-3SUM test.
    def probe_counts(rows,PP):
        # This is the exact local matrix product with the hash split into halves.
        # The early-row repetition exercises sharing identical matrix addresses.
        mid=(len(rows)+1)//2
        X={};Y={};ans={}
        for c,i,j in PP:
            target=H(proj(c),rows)
            u,v=target[:mid],target[mid:]
            pos=(i,u,j,v)
            if pos not in ans:
                if (i,u) not in X:
                    X[i,u]=Counter(sub(H(a,rows),u+(0,)*len(v)) for a in BA[i][1])
                if (j,v) not in Y:
                    Y[j,v]=Counter(sub((0,)*len(u)+v,H(b,rows)) for b in BB0[j][1])
                ans[pos]=sum(a*Y[j,v].get(l,0) for l,a in X[i,u].items())
        return {P:ans[(P[1],H(proj(P[0]),rows)[:mid],
                      P[2],H(proj(P[0]),rows)[mid:])] for P in PP}

    for _ in range(n.bit_length()+2):
        if not using:return False,stats
        W=[]
        for k in range(q):
            W.append(min(vectors,key=lambda t:sum(probe_counts(W+[t],using).values())))
        D=probe_counts(W,using)
        E={P:v-forbidden.get(P,0) for P,v in D.items()}
        assert all(x>=0 for x in E.values())
        stats["stages"]+=1
        stats["subtractions"]+=sum(forbidden[P] for P in using)
        if controls:
            FF=0
            for c,i,j in using:
                exact=true[c,i,j]
                false=sum(add(a,b)!=proj(c) and H(add(a,b),W)==H(proj(c),W)
                          for a in BA[i][1] for b in BB0[j][1])
                assert E[c,i,j]==exact+false
                FF+=false
            assert 2*FF<=len(using)
        if 2*sum(D.values())>len(using) and 2*sum(E.values())<=len(using)+2*budget:
            stats["blocked_false_yes"]+=1
        if 2*sum(E.values())>len(using)+2*budget:
            if controls and excluded<=budget:assert sum(allowed[x] for x in using)>0
            stats["early_yes"]+=1
            return True,stats
        new=[P for P in using if E[P]]
        assert 2*len(new)<=len(using)+2*budget
        using=new
    for c,i,j in using:
        Bj=set(BB0[j][1])
        for a in BA[i][1]:
            b=sub(proj(c),a)
            if b in Bj and valid(a,b,c):return True,stats
    return False,stats

def controls():
    rng=Random(6847366017)
    main=Counter();joins=Counter();counts=Counter()
    # Complete rank-one first-side aliases: all c have the same projected vector.
    U=list(product(range(3),repeat=4))
    A=[a for a in U if all(x for x in a)]
    B=[neg(a) for a in A]
    C=[c for c in product((0,3),repeat=4) if 3 in c]
    F,K,E,hits=enum_defects(A,B,C)
    assert len(F)==len(A)*len(C)
    ans,stats=stage(A,B,C,F,3,True)
    assert not ans and stats["blocked_false_yes"] and stats["projected_aliases"]==len(C)-1
    main.update(stats);joins.update(K)
    C0=(0,0,0,0)
    C.append(C0)
    F,K,E,hits=enum_defects(A,B,C)
    assert len({c for a,b,c in literal(A,B,C)})==1
    ans,stats=stage(A,B,C,F,3,True);assert ans
    main.update(stats);joins.update(K)
    for case in range(64):
        d=2+case%2
        space=list(product(range(3),repeat=d));cspace=list(product(range(4),repeat=d))
        A=rng.sample(space,rng.randint(4,min(10,len(space))))
        B=rng.sample(space,rng.randint(4,min(10,len(space))))
        true={T(a,b) for a in A for b in B}
        invalid=[c for c in cspace if c not in true]
        C=rng.sample(invalid,min(8,len(invalid)))
        if case%2:C.append(rng.choice(sorted(true)))
        oracle=literal(A,B,C)
        F,K,E,hits=enum_defects(A,B,C)
        assert F==all_arithmetic(A,B,C)-oracle
        ans,stats=stage(A,B,C,F,2+case%3,True)
        assert ans==bool(oracle)
        main.update(stats);joins.update(K);counts[ans]+=1
    for case in range(24):
        d=3;space=list(product(range(3),repeat=d))
        A=rng.sample(space,9);B=rng.sample(space,8);C=rng.sample(space,10)
        full=sorted(all_arithmetic(A,B,C))
        F=set(full if case%2 else full[:-1])
        ans,stats=stage(A,B,C,F,3,True)
        assert ans==bool(set(full)-F)
        main.update(stats)
    assert set(joins)=={0,1,2} and main["blocked_false_yes"]>0
    print("64 edited-table oracle cases (32 YES/32 NO); 24 arbitrary exact-exclusion cases; two complete alias cases")
    print("all three smallest-pair join directions, staged matrix counts and forbidden subtractions verified")
    print(f"{main['stages']} stages, {main['subtractions']} subtractions charged incl. repeats, "
          f"{main['blocked_false_yes']} raw early-YES certificates blocked, {main['projected_aliases']} aliases")

if __name__=='__main__':controls()

def disallow_count(A,B,C,valid):
    return sum(not valid(a,b,c) for a,b,c in all_arithmetic(A,B,C))

def speculate(A,B,C,valid,controls=False):
    A,B,C=tuple(map(lambda u:sorted(set(u)),(A,B,C)))
    n=max(len(A),len(B),len(C),2)
    sb=set(B);stats=Counter()
    budget=0
    while True:
        # Fixed small-instance block size, to exercise multiple probes.
        yes,S=stage(A,B,C,set(),3,controls,budget,valid)
        stats.update(S)
        if not yes:return None,stats
        remaining=C
        while len(remaining)>1:
            cut=len(remaining)//2
            yes,S=stage(A,B,remaining[:cut],set(),3,controls,budget,valid)
            stats.update(S)
            if yes:
                remaining=remaining[:cut]
                continue
            yes,T=stage(A,B,remaining[cut:],set(),3,controls,budget,valid)
            stats.update(T)
            if not yes:
                stats["both_children_no"]+=1
                remaining=None
                break
            remaining=remaining[cut:]
        if remaining:
            c=remaining[0]
            for a in A:
                b=sub(proj(c),a)
                if b in sb and valid(a,b,c):return (a,b,c),stats
        stats["failed_guesses"]+=1
        if controls:assert budget<disallow_count(A,B,C,valid)
        budget=max(1,2*budget)
        assert budget<max(2,2*n*n)

def speculative_controls():
    rng=Random(79279813);log=Counter()
    # Every projected C alias produces arithmetic solutions. None is allowed.
    U=list(product(range(3),repeat=4))
    A=[a for a in U if all(x for x in a)]
    B=[neg(a) for a in A]
    C=[c for c in product((0,3),repeat=4) if 3 in c]
    valid=lambda a,b,c:T(a,b)==c
    got,stats=speculate(A,B,C,valid,True)
    assert not got and stats["failed_guesses"]>0
    log.update(stats)
    # Forced detour: a lexicographically smaller projected alias is inadmissible.
    az=[(0,1,1)]
    bz=[neg(az[0])]
    cz=[(0,0,0),(3,0,0)]
    got,stats=speculate(az,bz,cz,valid,True)
    assert got==(az[0],bz[0],cz[1]) and stats["failed_guesses"]>0
    log.update(stats)
    # At budget 2 a parent with four forbidden true triples says speculative YES,
    # but each two-triple child says NO. This must trigger budget doubling.
    A2=[(1,0),(0,1)];B2=[neg(a) for a in A2];C2=[(0,3),(3,0)]
    always_false=lambda a,b,c:False
    y,_=stage(A2,B2,C2,set(),3,True,2,always_false)
    y0,_=stage(A2,B2,C2[:1],set(),3,True,2,always_false)
    y1,_=stage(A2,B2,C2[1:],set(),3,True,2,always_false)
    assert y and not y0 and not y1
    w,stats=speculate(A2,B2,C2,always_false,True)
    assert w is None and stats["both_children_no"]
    log.update(stats)
    for trial in range(34):
        d=2+trial%2
        V=list(product(range(3),repeat=d))
        a=rng.sample(V,min(8,len(V)));b=rng.sample(V,min(9,len(V)))
        truth={T(x,y) for x in a for y in b}
        false=list(sorted(set(product(range(4),repeat=d))-truth))
        c=rng.sample(false,min(7,len(false)))
        if trial%2:c.append(rng.choice(sorted(truth)))
        w,S=speculate(a,b,c,valid,True)
        assert bool(w)==bool(literal(a,b,c))
        if w:assert w in literal(a,b,c)
        log.update(S)
    for trial in range(10):
        d=2;V=list(product(range(3),repeat=d))
        a=rng.sample(V,7);b=rng.sample(V,8);c=rng.sample(V,8)
        full=all_arithmetic(a,b,c)
        allowed=set(sorted(full)[-1:]) if trial%2 else set()
        w,S=speculate(a,b,c,lambda u,v,z:(u,v,z) in allowed,True)
        assert (w in allowed if w else not allowed)
        log.update(S)
    print(f"47 unknown-budget search cases; {log['failed_guesses']} certified failed guesses; "
          f"{log['both_children_no']} parent-YES/children-NO detours; "
          f"{log['early_yes']} early speculative certificates; all literal output checks passed")

if __name__=='__main__':speculative_controls()

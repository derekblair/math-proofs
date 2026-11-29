"""Complete five missing resolutions: ≤18 first-line rows or forced peel to pencil."""
from itertools import combinations, product
from residual import OFF, anchor, blocks, byLine, complete, edge, validate
from pencil import covers, is_pencil, pencil, valid_kts

def center_and_pair(L):
    O=next(c for c in range(13) if sum(c not in OFF[l] for l in L)==3)
    l,m=[l for l in L if O in OFF[l]]
    return O,l,m

def rooted_rows(L,E):
    """Return target and mate rows paired through their common anchor block."""
    O,l,m=center_and_pair(L)
    AB=lambda l,m: [O,*sorted(OFF[l]-OFF[m])]
    F=anchor(L,l,E,AB(l,m)); G=anchor(L,m,E,AB(m,l))
    if F is None or G is None:return l,m,O,[]
    rem=sorted(OFF[l]&OFF[m]-{O})
    assert len(rem)==5 and F[0][O]==G[0][O]
    pairs=[]
    for f,g in zip(F,G):
        assert f[O]==g[O]
        D=[]
        for c in rem:
            C=[x for x in blocks(c) if edge(f[O],x) in E]
            assert len(C)==2
            D.append([(a,b) for a,b in (C,C[::-1])
                      if all(edge(a,w) in E for w in f.values())
                      and all(edge(b,w) in E for w in g.values())])
        for x in product(*D):
            a,b=zip(*x)
            if not all(edge(u,v) in E for side in (a,b) for u,v in combinations(side,2)):continue
            pairs.append((tuple(sorted((*f.values(),*a))),tuple(sorted((*g.values(),*b)))))
    return l,m,O,pairs

def binary_covers(rows, need, anchors, audit=None):
    """Exact SCC enumeration after one baseline cover; rows grouped ≤2 per anchor."""
    home={}
    for R in rows:
        a,=set(R)&set(anchors)
        home.setdefault(a,[]).append(R)
    assert len(anchors)==9 and all(len(h)<=2 for h in home.values())
    base=next(covers(rows,need),None)
    if base is None:return
    where={b:i for i,R in enumerate(base) for b in R}
    alt=[]
    for R in base:
        a,=set(R)&set(anchors)
        alts=[S for S in home[a] if S!=R]
        alt.append(alts[0] if alts else None)
    D=[({where[b] for b in S if where[b]!=i} if S else set())
       for i,S in enumerate(alt)]
    for i,S in enumerate(alt):
        if S is not None: assert D[i]
    reach=[{i}|D[i] for i in range(9)]
    for k in range(9):
        for i in range(9):
            if k in reach[i]:reach[i]|=reach[k]
    todo=set(range(9)); valid=[]
    while todo:
        i=min(todo)
        C={j for j in reach[i] if i in reach[j]}
        assert C<=todo
        todo-=C
        if len(C)<2 or not all(alt[j] and D[j]<=C for j in C):continue
        repl=[b for j in C for b in alt[j]]
        old={b for j in C for b in base[j]}
        if len(repl)==len(old) and set(repl)==old: valid.append(C)
    if audit is not None:audit["optional_sccs"]=len(valid)
    assert len(valid)<=4
    for S in product((False,True),repeat=len(valid)):
        flipped={i for yes,C in zip(S,valid) if yes for i in C}
        yield tuple(alt[i] if i in flipped else R for i,R in enumerate(base))

def five(L,E,T,*,abstract_control=False,audit=None):
    """Exact on real KTS; abstract control mode only for nonpencil-five tests."""
    L=tuple(sorted(L)); E=frozenset(E)
    if len(L)!=5 or len(set(L))!=5 or any(not 0<=l<13 for l in L) or not validate(L,E):
        raise ValueError("not a degree-valid five-line residual")
    if T is None and not abstract_control: raise ValueError("no triple data")
    if T is not None and (not valid_kts(T) or any(set(T[a])&set(T[b]) for a,b in E)):
        raise ValueError("not a valid Kirkman triple graph")
    if audit is not None:audit.update(first_rows=0,covers=0,answers=0)
    Pi=next((P for P in combinations(L,4) if is_pencil(P)),None)
    if Pi:
        l,=set(L)-set(Pi)
        O=next(c for c in OFF[l] if all(c not in OFF[m] for m in Pi))
        P=anchor(L,l,E,[O,*sorted(OFF[l]-{O})])
        if P is None:return
        W=tuple(tuple(sorted(q.values())) for q in P)
        if audit is not None:audit.update(first_rows=9,covers=1)
        rest=E-byLine([W]); partial={}
        for R in pencil(Pi,rest,T,audit=partial,abstract_control=abstract_control):
            if audit is not None:audit["answers"]+=1
            yield {l:W,**R}
        if T is not None: assert partial.get("covers",0)<=256
        if audit is not None:audit["pencil"]=partial
        return
    l,m,O,pairs=rooted_rows(L,E)
    partner=dict(pairs)
    assert len(partner)==len(pairs)
    if audit is not None:audit["first_rows"]=len(partner)
    need={b for c in OFF[l] for b in blocks(c)}
    if T is not None:
        assert len(partner)<=18
        C=binary_covers(list(partner),need,blocks(O),audit)
    else:
        C=covers(list(partner),need)
    for A in C:
        if audit is not None:audit["covers"]+=1
        B=tuple(partner[q] for q in A)
        if len({b for row in B for b in row})!=81:continue
        try: used=byLine([A,B])
        except AssertionError: continue
        R=complete([i for i in L if i not in (l,m)],E-used,T)
        if R is None:continue
        Q={l:A,m:B,**R}
        assert byLine(Q.values())==E
        if audit is not None:audit["answers"]+=1
        yield Q

def cli():
    import argparse,json
    ap=argparse.ArgumentParser(description="Exact five-missing-lines residual solver")
    ap.add_argument("json",help="input containing triples, missing lines and residual edges")
    args=ap.parse_args()
    with open(args.json) as f:j=json.load(f)
    A={}
    for p in five(j["missing"],map(lambda e:edge(*e),j["edges"]),j["triples"],audit=A):
        print(json.dumps(p,sort_keys=True))
    import sys
    print(json.dumps(A,sort_keys=True),file=sys.stderr)
if __name__=="__main__": cli()

#!/usr/bin/env python3
"""Literal replay of the unique bounded-port annotation, not a finite type compiler."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random
from urm_records import InvalidRecord, decode, encode, evaluate


def leaves(t):
    if t[0]=='v':
        return [t[1]]
    if t[0]=='u':
        return leaves(t[1])+leaves(t[2])
    return leaves(t[-1])


def pairs(a,b):
    for k in range(min(len(a),len(b))+1):
        for ia in combinations(range(len(a)),k):
            for ib in combinations(range(len(b)),k):
                for bb in permutations(ib):
                    yield tuple(zip(ia,bb))


def canon(a,b):
    return (a,b) if a<b else (b,a)


def combine(t):
    kind=t[0]
    if kind=='v':
        _,v,i=t
        return {v:i},set(),[((),frozenset()),((v,),frozenset())]
    if kind=='u':
        _,left,right=t
        lc,le,lp=combine(left); rc,re,rp=combine(right)
        labels=lc|rc; out=[]
        for aa,am in lp:
            for bb,bm in rp:
                for ixs in pairs(aa,bb):
                    ia={i for i,j in ixs}; ib={j for i,j in ixs}
                    port=tuple(a for i,a in enumerate(aa) if i not in ia)+tuple(b for i,b in enumerate(bb) if i not in ib)
                    if len(port)!=len({labels[x] for x in port}):
                        continue
                    chosen={canon(aa[i],bb[j]) for i,j in ixs}
                    out.append((port,am|bm|chosen))
        return labels,le|re,out
    _,a,b,child=t
    lab,ed,pr=combine(child)
    if kind=='r':
        ll={v:b if i==a else i for v,i in lab.items()}
        pp=[(po,ma) for po,ma in pr if len(po)==len({ll[x] for x in po})]
        return ll,ed,pp
    if kind=='j':
        ee={canon(u,v) for u in lab for v in lab if lab[u]==a and lab[v]==b}
        return lab,ed|ee,pr
    raise AssertionError


def ordinary_matchings(es):
    es=list(es)
    def go(i,used):
        if i==len(es):
            yield frozenset()
            return
        yield from go(i+1,used)
        u,v=es[i]
        if u not in used and v not in used:
            for tail in go(i+1,used|{u,v}):
                yield tail|{es[i]}
    yield from go(0,set())


def unique(es,m):
    touched={u for e in m for u in e}
    def perfect(u):
        if not u:
            return 1
        s=min(u)
        return sum(perfect(u-{s,v}) for v in u if canon(s,v) in es)
    return perfect(touched)==1


def hereditary_bridge(es,m):
    for k in range(1,len(m)+1):
        for s in combinations(m,k):
            vertices={v for e in s for v in e}
            def bridge(e):
                used={e[0]}
                while True:
                    new=used|{v for v in vertices for u in used if canon(u,v) in es-{e}}
                    if new==used:
                        return e[1] not in new
                    used=new
            if not any(bridge(e) for e in s):
                return False
    return True


def expr(vs,k,rng):
    if len(vs)==1:
        return ('v',vs[0],rng.randrange(k))
    i=rng.randrange(1,len(vs))
    t=('u',expr(vs[:i],k,rng),expr(vs[i:],k,rng))
    for _ in range(rng.randrange(7)):
        a,b=rng.sample(range(k),2)
        t=(rng.choice(('j','j','j','r')),a,b,t)
    return t


def check(t):
    _,es,progs=combine(t)
    count=Counter(m for p,m in progs if not p and m<=es and hereditary_bridge(es,m))
    brute={m for m in ordinary_matchings(es) if unique(es,m)}
    assert count==Counter({m:1 for m in brute}), (t,es,count,brute)
    for ports, matching in progs:
        active, records = encode(t, matching)
        state = evaluate(t, active.union(ports), records)
        assert state.edges == es and state.pairs == matching
        assert set(state.ports.values()) == set(ports)
    recovered = set()
    for matching in ordinary_matchings(es):
        try:
            result = decode(t, *encode(t, matching))
        except InvalidRecord:
            assert matching not in brute
            continue
        assert result == matching
        if unique(es, result):
            recovered.add(result)
    assert recovered == brute
    return len(progs),len(brute)


def negative_cases():
    a, b, c = ('v',0,0), ('v',1,1), ('v',2,2)
    t = ('u',a,b)
    triple = ('u',a,('u',b,c))
    for term, covered, records in [
        (t, set(), []), (t, set(), [set(), set()]), (t, {3}, [set()]),
        (t, {0}, [{(0,1)}]), (('u',a,a), set(), [set()]),
        (('u',a,('v',1,0)), {0,1}, [set()]),
        (('r',0,1,t), {0,1}, [set()]),
        (triple, {0,1,2}, [set(), {(0,1),(0,2)}]),
        (('u',('u',b,c),a), {0,1,2}, [set(), {(1,0),(2,0)}]),
    ]:
        try:
            evaluate(term, covered, records)
        except InvalidRecord:
            continue
        raise AssertionError((term, covered, records))
    for records in [[set()], [{(0,1)}]]:
        try:
            decode(t, {0,1}, records)
        except InvalidRecord:
            continue
        raise AssertionError(records)
    assert decode(('j',0,1,t), {0,1}, [{(0,1)}]) == {(0,1)}


def exhaustive_streams():
    # Every subset of the two-label square, including non-partial relations.
    square = list(product(range(2), repeat=2))
    alphabet = [frozenset(r) for n in range(5) for r in combinations(square,n)]
    a, b, c, d = [('v',x,x%2) for x in range(4)]
    terms = [
        ('j',0,1,('u',('u',a,b),('u',c,d))),
        ('j',0,1,('u',('r',0,1,('j',0,1,('u',a,b))),c)),
        ('u',a,('j',0,1,('u',b,c))),
    ]
    tested = accepted = 0
    for term in terms:
        vs = leaves(term)
        _, es, candidates = combine(term)
        expected = Counter(m for ports,m in candidates if not ports and m <= es)
        actual = Counter()
        for n in range(len(vs)+1):
            for active in combinations(vs,n):
                for records in product(alphabet, repeat=len(vs)-1):
                    tested += 1
                    try:
                        m = decode(term, set(active), records)
                    except InvalidRecord:
                        continue
                    assert encode(term,m) == (set(active),records)
                    actual[m] += 1
                    accepted += 1
        assert actual == expected and all(v == 1 for v in actual.values())
    print(f'{tested} record streams with covered sets; {accepted} valid decodings')


def main():
    negative_cases()
    exhaustive_streams()
    rng=Random(519221)
    z=[0,0]
    exprs=0
    for n in range(1,8):
        for i in range(26):
            vs=list(range(n)); rng.shuffle(vs)
            x,y=check(expr(vs,rng.choice((2,3,4)),rng))
            z[0]+=x;z[1]+=y;exprs+=1
    # Every E-edge can arrive long after the matching decisions at unions;
    # repeated E join must create no duplicate annotation.
    k33=('j',0,1,('j',0,1,('u',('u',('u',('v',0,0),('v',1,0)),('v',2,0)),
                                  ('u',('v',3,1),('u',('v',4,1),('v',5,1))))))
    x,y=check(k33); z[0]+=x;z[1]+=y;exprs+=1
    assert y==10
    print(f'{exprs} clique expressions; {z[0]} final annotated candidates; {z[1]} true URMs each represented once')


if __name__=='__main__':
    main()

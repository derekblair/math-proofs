"""Two exact invariant-color skeleton enumerations and support-stabilizer quotients."""
from collections import Counter
from itertools import permutations, product
from functools import lru_cache
from support_census import E, V, edge, MOVES, rows

def words(xs):
    return tuple(sorted(xs))

@lru_cache(None)
def pairs(vs):
    if not vs: return ((),)
    a,*t = vs
    return tuple(((a,b),)+s for b in t
                 for s in pairs(tuple(v for v in t if v!=b)))

# A pattern records its six loop tokens first and its block edges second.
ALL = tuple(sorted(sum(1<<v for v in V if L>>v&1) |
                   sum(edge[e]<<6 for e in Q)
                   for L in range(64) if L.bit_count()%2==0
                   for Q in pairs(tuple(v for v in V if not (L>>v&1)))))
assert len(ALL)==76 and len(set(ALL))==76
TOK = {w: tuple(i for i in range(21) if w>>i&1) for w in ALL}
GROUP6 = tuple(permutations(V))
PM = {w: tuple(sum(1<<p[i] if i<6 else edge[tuple(sorted((p[E[i-6][0]],p[E[i-6][1]])))]<<6
                       for i in TOK[w]) for p in GROUP6) for w in ALL}
assert all({x for x in vals}<=set(ALL) for vals in PM.values())

@lru_cache(None)
def loop_parts(m):
    if not m: return ((),)
    a=m&-m; out=[]; sub=m
    while sub:
        if sub&a and sub.bit_count()%2==0:
            out.extend((sub,)+q for q in loop_parts(m^sub))
        sub=(sub-1)&m
    return tuple(out)

def run(t):
    cap=tuple(2-sum(x>>i&1 for x in t) for i in range(15))
    orig=(1,)*6+cap
    pool=tuple(w for w in ALL if all(orig[i]>0 for i in TOK[w]))
    by={m:tuple(w for w in pool if w&63==m) for m in range(64)}
    need=list(orig)
    sol=set()
    def attach(w,delta):
        for i in TOK[w]: need[i]+=delta
    def tail(n,lo,seq):
        if not n:
            if not any(need):sol.add(words(seq))
            return
        for i in range(lo,len(by[0])):
            w=by[0][i]
            if all(need[j] for j in TOK[w]):
                attach(w,-1);tail(n-1,i,seq+(w,));attach(w,1)
    for partition in loop_parts(63):
        for part in product(*(by[m] for m in partition)):
            for w in part:attach(w,-1)
            if min(need)>=0:tail(5-len(partition),0,part)
            for w in part:attach(w,1)
    assert tuple(need)==orig

    # Independent branch-and-cover on the actual remaining token counts.
    # Select any positive residual token of minimum available pattern count.
    pool_by_token=tuple(tuple(w for w in pool if w>>i&1) for i in range(21))
    @lru_cache(None)
    def cover(s,n):
        if not n: return frozenset({()}) if not any(s) else frozenset()
        if not any(s):return frozenset()
        def viable(i):
            return tuple(w for w in pool_by_token[i]
                         if all(s[j]>0 for j in TOK[w]))
        options=min((viable(i) for i in range(21) if s[i]),key=len)
        output=set()
        for w in options:
            rem=tuple(r-(w>>i&1) for i,r in enumerate(s))
            output.update(words((w,)+q) for q in cover(rem,n-1))
        return frozenset(output)
    assert cover(orig,5)==sol
    assert all(len(s)==5 for s in sol)
    stab=[i for i,l in enumerate(zip(*(MOVES[x] for x in t))) if words(l)==t]
    pending=set(sol)
    reps=[]
    while pending:
        s=min(pending);orb={words(PM[w][j] for w in s) for j in stab}
        assert orb<=pending and len(stab)%len(orb)==0
        pending-=orb;reps.append((s,len(stab)//len(orb)))
    # Burnside check independent of seed/partition algorithm.
    fixed=sum(words(PM[w][j] for w in s)==s for s in sol for j in stab)
    assert fixed==len(stab)*len(reps)
    assert sum(len(stab)//h for _,h in reps)==len(sol)
    return len(sol),tuple(reps)

if __name__=='__main__':
    allr=[]
    for t,_,v in rows:
        if v[0]!='viable':continue
        n,rep=run(t)
        allr.append((t,n,len(rep),v[-1]))
        print(*t,n,len(rep),v[-1], flush=True)
    print('support-orbits',len(allr),'nonempty',sum(bool(n) for t,n,r,q in allr),
          'labeled-skeletons',sum(n for t,n,r,q in allr),'normalized-skeletons',sum(r for t,n,r,q in allr),
          'pre-stabilizer-words',sum(r*q for t,n,r,q in allr))

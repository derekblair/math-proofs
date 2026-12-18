#!/usr/bin/env python3
"""Finite independent controls of the ideal-cycle witness theorem."""
from functools import lru_cache
from itertools import combinations, product

def masks(n, limit):
    return [sum(1<<i for i in C) for k in range(min(n,limit)+1) for C in combinations(range(n),k)]

def runs(n, s):
    """Connected components by BFS, intentionally not interval arithmetic."""
    out = []
    unseen = s
    while unseen:
        component = 0
        wave = unseen & -unseen
        while wave:
            bit = wave & -wave
            wave ^= bit
            if component & bit:
                continue
            component |= bit
            i = bit.bit_length()-1
            wave |= s & ~component & ((1 << ((i+1) % n)) | (1 << ((i-1) % n)))
        unseen &= ~component
        out.append(component)
    return out

def literal_obligations(n, t):
    all_ = (1 << n)-1
    return [(r, i) for r in masks(n, t) for i in runs(n, all_ ^ r)]

def exact(n, t, serving, details=False):
    obs = literal_obligations(n,t)
    c = {}
    for h in range(1, 1<<n):
        bits = sum(1 << j for j,(r,i) in enumerate(obs) if not h&r and h&i == i)
        if bits:
            c[h] = bits
    # Free rows can all be supplied when measuring the serving tail.
    remaining = (1 << len(obs))-1
    for h, bits in c.items():
        if not h&serving:
            remaining &= ~bits
    eligible = [h for h in c if h & serving]
    choices = [[] for _ in obs]
    for h in eligible:
        for i in range(len(obs)):
            if c[h] >> i & 1:
                choices[i].append(h)
    @lru_cache(None)
    def solve(s):
        if not s: return 0, 1
        candidates = [choices[i] for i in range(len(obs)) if s >> i & 1]
        q = min(candidates,key=len)
        best, number = n*(n+1)+1, 0
        for h in q:
            k,r = solve(s & ~c[h])
            k += 1
            if k<best:best,number=k,r
            elif k==best:number+=r
        return best, number
    v=solve(remaining)
    return v if details else v[0]

def covered(n,t,family):
    return all(i in family or any((h&r)==0 and (h&i)==i for h in family) for r,i in literal_obligations(n,t))

def span(rows):
    out = {0}
    for row in rows:
        out |= {v^row for v in out}
    return out

def literal_test(n):
    """Compare all restrictions with true F2 row span, no component reasoning."""
    U=(1<<n)-1
    fam={U^r for r in masks(n,2)}
    edges=[(1<<i)|(1<<((i+1)%n)) for i in range(n)]
    count=0
    for r, erows, srows in product(masks(n,2),range(1<<n),range(1<<n)):
        pairs=[x for i,x in enumerate(edges) if erows>>i&1]
        rows=pairs+[1<<i for i in range(n) if (r|srows)>>i&1]
        unrestricted=span(rows)
        eligible={h:span([v&h for v in rows]) for h in fam if not h&r}
        for chal in range(1<<n):
            assert (chal not in unrestricted)==any(chal&h not in rs for h,rs in eligible.items())
            count+=1
    return count

def construction(n):
    U=(1<<n)-1
    intervals={h for h in range(1,1<<n) if len(runs(n,h))==1}
    A=list(range(0,n-1,2))
    w=max(1,(len(A)-1).bit_length())
    code={sum(1<<i for j,i in enumerate(A) if j>>k&1==b)
          for b in (0,1) for k in range(w)}
    return intervals - {1<<i for i in A} | code - {0}

def main():
    checked=0
    for n in range(3,7):
        U=(1<<n)-1
        card=1+n*(n+1)//2
        fam={U^r for r in masks(n,2)}
        assert len(fam)==card and covered(n,2,fam)
        # The DP's count may overcount identical subcovers in general.
        # Count one therefore yields uniqueness independently in these cases.
        if n<=5:
            assert exact(n,2,U,True)==(card,1)
        for S in range(1<<n):
            want=0 if S==0 else card-(n if S.bit_count()==1 else 1 if S.bit_count()==2 else 0)
            assert sum(bool(S&h) for h in fam)==want
            if n<=5:
                assert exact(n,2,S)==want
                checked+=1
        for t in range(2,n+1):
            lower=1+2*n+sum(min(n,(t-1)*(ell+1)) for ell in range(1,n-2))
            if n<=5:
                v=exact(n,t,U)
                assert lower<=v<=1+n*(n-1)
                if t>=(n+1)//2+1: assert v==lower==1+n*(n-1)
    strict=0
    for n in range(3,17):
        h=construction(n)
        assert covered(n,3,h)
        strict+=len(h)<1+n*(n-1)
    # Explicit larger, strict t=3 control without enumerating 2^n supports.
    n=40
    U=(1<<n)-1
    A=list(range(0,n-1,2))
    intervals={sum(1<<((i+j)%n) for j in range(ell)) for i in range(n) for ell in range(1,n)}|{U}
    code={sum(1<<i for j,i in enumerate(A) if j>>k&1==b) for b in (0,1) for k in range((len(A)-1).bit_length())}
    h=intervals-{1<<i for i in A}|code-{0}
    assert len(h)==1+n*(n-1)-10 and covered(n,3,h)
    print("exact weighted t=2 optima",checked)
    print("literal binary row-span comparisons",sum(literal_test(n) for n in (3,4)))
    print("larger t=3 construction support count",len(h))
    print("passed")

if __name__=='__main__':main()

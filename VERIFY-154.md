# Verification of PR #154 · Sharp dyadic cycle bounds in regular A₅ lifts

**Verification in progress.** The fresh Lean build, axiom check, kernel replay and PDF builds are waiting on the shared build lock. This preliminary receipt records the independent numerical check. The final verdict will follow the checks.

[Paper source](preprints/a5-lifts/paper.tex) · [Proof map](lean/docs/a5-lifts.md) · [Lean entry point](lean/MathProofs/A5Lifts.lean)

## Direct count without a symmetry quotient

I also checked the same histogram by a shorter calculation that uses the proposed Lean result for the last column. For $L=4,8$ count assignments avoiding any cyclically nonbacktracking closed lift of length $L$. For $L=4$ this excludes exactly the 4-cycles. For $L=8$ it excludes both 4- and 8-cycles. Indeed a square traversed twice qualifies. Conversely if an 8-step closed lift repeats a vertex before the return, a shortest segment between equal vertices has length at most four. Bipartiteness and the absence of immediate reversals force this segment to be a simple square.

For each word delete tree factors and rotate to bring its highest-index chord $x$ first. Reverse the orientation if needed. In these finite lists that chord occurs once or twice, always in the same direction after orientation, as checked below. For $xU$ forbid $x=U^{-1}$. For $xUxV$ store a bit for each $x$ satisfying $V=(xUx)^{-1}$. A prefix only needs the tests whose final variable has just become available. All 60 choices of that variable fit in one bit set. The last level counts the remaining bits directly.

<details>
<summary>Standalone numerical check in Python 3.10+ using the standard library</summary>

```python
from itertools import permutations

def even(p):
    return sum(a > b for i,a in enumerate(p) for b in p[i+1:]) % 2 == 0

A = [p for p in permutations(range(5)) if even(p)]
M = [[A.index(tuple(p[i] for i in q)) for q in A] for p in A]
I = [row.index(0) for row in M]
twice = [[0]*60 for _ in A]
for u in range(60):
    for x in range(60):
        v = I[M[M[x][u]][x]]
        twice[u][v] |= 1 << x

def avoid(n, length):
    chords = ([(1,4),(1,5),(2,4),(2,5)] if n == 6 else
              [(2,3),(4,5),(4,6),(5,7),(6,7)])
    idx = {e:i for i,e in enumerate(chords,1)}
    idx.update({(b,a):-i for (a,b),i in list(idx.items())})
    def adj(u,v):
        return u//3 != v//3 if n == 6 else (u^v) in (1,2,4)
    r = len(chords)
    tests = [set() for _ in range(r+1)]
    def extend(p):
        if len(p) < length:
            for v in range(n):
                if adj(p[-1],v) and (len(p)<2 or p[-2]!=v):
                    extend(p+(v,))
            return
        if not adj(p[-1],p[0]) or p[1]==p[-1] or p[-2]==p[0]:
            return
        w = tuple(idx[e] for e in zip(p,p[1:]+p[:1]) if e in idx)
        k = max(map(abs,w))
        if -k in w:
            w = tuple(-i for i in reversed(w))
        assert -k not in w and w.count(k) in (1,2)
        j = w.index(k)
        t = w[j+1:]+w[:j]
        if k in t:
            j = t.index(k)
            tests[k].add((t[:j],t[j+1:]))
        else:
            tests[k].add((t,None))
    for v in range(n):
        extend((v,))

    labels = [0]*(2*r+1)
    def prod(w):
        g = 0
        for i in w:
            g = M[g][labels[i]]
        return g
    def count(k):
        allowed = (1<<60)-1
        for u,v in tests[k]:
            mask = 1 << I[prod(u)] if v is None else twice[prod(u)][prod(v)]
            allowed &= ~mask
        if k == r:
            return allowed.bit_count()
        total = 0
        while allowed:
            x = allowed.bit_length()-1
            allowed ^= 1 << x
            labels[k], labels[-k] = x, I[x]
            total += count(k+1)
        return total
    return count(1)

for n in (6,8):
    print(n, avoid(n,4), avoid(n,8), flush=True)
```

</details>

```text
6 11121500 371280
8 703008895 82888680
```

The output columns are base order, count avoiding 4, and count avoiding both 4 and 8. Subtract consecutive counts starting from $60^4$ or $60^5$ to obtain the first two bins. Subtract the claimed remainder from the last output column to obtain the bin for 16. This check has no orbit weights, dossier inputs or Lean proof dependencies in its computation.

# Verification of PR #160 · Adaptive and static bounds for ideal rotating shares

**Verification in progress.** The numerical check and proof source are complete. The fresh build, axiom audit, kernel replay and typesetting runs are queued on the shared lock. The results below describe the mathematical argument. The final verdict follows those checks.

[TeX](preprints/ideal-refresh/paper.tex) · [Lean](lean/MathProofs/IdealRefresh.lean) · [Proof map](lean/docs/ideal-refresh.md)

## Statement review

I compared the [original paper claim](research/reports/2026-11-29-ideal-adaptive-refresh/README.md) with [the new public statements](lean/MathProofs/IdealRefresh/Main.lean). The original [Lean companion](research/reports/2026-11-29-ideal-adaptive-refresh/refresh-row-optima.lean) treats the normalized truth tables. The new proof starts with the raw worlds and includes the full reduction, optimization over decisions, chronological witnesses and repeated-product law.

* **Sample space.** Seven independent fair bits are represented by `World`. `coordinates` is a two-sided equivalence with the four endpoint bits and three other bits. `card_world` and `score_eq` justify the denominator 128 and the split into sixteen eight-world problems. The decoder must get both target bits correct.
* **Local upper bound.** Fixing the endpoint values allows simulation of both outer queries. The remaining tree has only two middle queries, in either order. For the adaptive plan the maximum correct counts per branch with $k=0,1,2,3,4$ selected entries are bounded by $0,2,2,3,4$. The two caps sum to at most five. For static tables the upper bound is sixteen correct worlds **summed over the four row-flip pairs**. It would be false to assert four for each pair. `decode_le` permits any final decoder. `row_bounds` checks all 256 ordered pairs of tables by kernel reduction.
* **Strategies.** The inductive predicate `Play` allows early stopping, selecting the next site and copy from past replies, and an arbitrary final vector guess at a leaf. Every branch erases its one queried site. Fixed tables are quantified outside the entire strategy, with separate choices for each copy and site. The clock flag permits either a global chronological restriction or no ordering restriction. No query reads more than one view of one copy.
* **Exactness.** `adaptivePlan` and `staticPlan` achieve 80 and 64 correct raw worlds using four chronological queries. `repeat_schedule` executes all copies in global time order. `interleaved_le` bounds even interleavings chosen from the transcript, using products of optimal local weighted counts. `adaptive_count` and `static_count` give $80^r$ and $64^r$ correct tuples out of $128^r$. `headline` proves both greatest achievable probabilities over the rationals for every $r$ including zero. `mixture_le` covers finite independent mixtures with rational weights. The ordinary averaging argument for general independent coins is in the paper.
* **Comparison.** The first-coordinate pairs of times are 01 and 23. The only second-coordinate pair is 12, intersecting both. Hence coordinate routing obtains one bit. No single time or coordinate covers all three pairs, while both coordinates cover them. The resulting cover cost is two. These elementary comparisons are in the manuscript and are independent of the formal optimization.

## Independent raw-world enumeration

I wrote the following check using just the original seven-bit coordinates. For each of $16^4$ fixed table assignments it splits the 128 worlds by the four replies, then takes the largest target count in every resulting bin. The adaptive calculation instead memoizes the subset of remaining worlds and the unused views. Binary answers contribute the sum of the two continuation counts. The order-restricted version tries only the earliest unused view. Filling skipped sites with constants makes four queries sufficient to model stopping. This calculation and both explicit witness checks agree with the Lean results. None is used as a premise.

<details>
<summary>Standalone check in Python 3.10+ using the standard library</summary>

```python
from itertools import product
from functools import cache
from collections import Counter

worlds=list(product((0,1),repeat=7))
def views(s,t,u,v,a,b,c):
    return ((s^u,t^a),(u,b),(s^v,t^b),(v,c))
keys=[sum(1<<i for i,w in enumerate(worlds) if w[:2]==k)
      for k in product((0,1),repeat=2)]
def table(j,m):
    bits=0
    for i,w in enumerate(worlds):
        x,y=views(*w)[j]
        if m>>(2*x+y)&1: bits |= 1<<i
    return bits
masks=[[table(j,m) for m in range(16)] for j in range(4)]
all_worlds=(1<<128)-1
@cache
def leaf(w):
    return max((k&w).bit_count() for k in keys)
def fixed_tables(rect,j):
    if j==4:
        yield sum(map(leaf,rect))
        return
    for mask in masks[j]:
        children=tuple(z for w in rect for z in (w&mask,w&~mask) if z)
        yield from fixed_tables(children,j+1)
@cache
def optimum(w,available,chrono):
    if not available or not w: return leaf(w)
    sites=available[:1] if chrono else available
    return max(optimum(w&mask,tuple(k for k in available if k!=j),chrono)+
               optimum(w&~mask,tuple(k for k in available if k!=j),chrono)
               for j in sites for mask in masks[j])
hist=Counter(fixed_tables([all_worlds],0))
print('fixed',sorted(hist.items()))
assert sum(hist.values())==16**4 and max(hist)==64
for c in (True,False):
    optimum.cache_clear()
    result=optimum(all_worlds,(0,1,2,3),c)
    print('chronological' if c else 'any',result,optimum.cache_info())
    assert result==80
for small in (True,False):
    wins=0
    for w in worlds:
        ((r,_),(u,y),(h,z),(q,_))=views(*w)
        first=r
        second=(u==first and y==0) if small else u
        third=z if small and second else h
        fourth=q
        if small:
            guess=(0,third) if second else (third^fourth,0)
        else:
            guess=(first^second,0)
        wins+=guess==w[:2]
    print('witness',small,wins)
    assert wins==(80 if small else 64)
```

</details>

```text
fixed [(32, 14336), (40, 11264), (48, 19584), (49, 2048), (52, 2816), (54, 2048), (56, 6656), (60, 2048), (64, 4736)]
chronological 80 CacheInfo(hits=69892, misses=45821, maxsize=None, currsize=45821)
any 80 CacheInfo(hits=467162, misses=57127, maxsize=None, currsize=57127)
witness True 80
witness False 64
```

The fixed histogram lists pairs of correct-world counts and numbers of table tuples. The two adaptive runs visit 45,821 and 57,127 states, respectively, including empty and terminal subsets. Of the 65,536 fixed choices, 4,736 attain 64. The witness rows show the adaptive and static plans in that order.

## Other material on the branch

The title and the opening result in the [dossier](research/reports/2026-11-29-ideal-adaptive-refresh/) concern the four rotating views. The additional reports use different observation models. The verdict does not extend the Lean theorem to multipartite simulation, second moments, Shannon information, rank-constrained Fourier design, public labels, quantum states or the [quaternary pad optimum](research/reports/pq-quaternary-pad-optimum/QUATERNARY-PAD-OPTIMUM.md). In particular, none of the quantitative conclusions here concerns a deployed system.

**Boundary correction in the [guarded nonlinear note](research/reports/2026-11-29-ideal-adaptive-refresh/pq-guarded-nonlinear-refresh.md).** Its assertion that the projected law is never uniform on a proper affine coset needs $m>1$. The stated odd-$m$ range includes $m=1,d=2$. Over the two-element field $x^3=x$, so a fair input gives exactly $(0,0)$ and $(1,1)$ with equal probability. These form the diagonal subgroup, missing $(0,1)$. Their parity is always zero. The prepared Lean audit checks injectivity, the exact range, the group identity, closure under XOR and the constant parity using `Boundary.diagonal`. Every element is its own inverse. For odd $m\ge 3$ the note's spectral value $2^{-(m-1)/2}$ is strictly below one, whereas a proper affine coset has a nonzero linear form constant on it. The exception leaves the displayed spectral formula at $m=1$ and the $m=281$ illustration unaffected.

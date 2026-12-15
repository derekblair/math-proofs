# A uniform bound for three affine strips

This supplement to [Dyadic cycles in Schreier dipoles](paper.pdf) proves that the three long models of Appendices A and B all contain a simple cycle of length 4, 8, 16 or 32. The proof uses three certificates and the common verifier below. The [Lean development](../../lean/MathProofs/SchreierDipole/StripRoots.lean) checks these walks and branches using explicit integer combinations. The verifier here provides a separate way to check the compact data.

## Slope zero

Take any abelian group $M$, an automorphism $T$ and three elements $v_0,v_1,v_2$ of $M$. On two copies of $\{0,1,2\}\times M$ use the following edges from the left to the right.

| Label | From $(e,b)$ to | Domain |
| --- | --- | --- |
| 0 | $(e,b)$ | All levels |
| 1 | $(e+1,b)$ | $e=0,1$ |
| 2 | $(e,Tb+v_e)$ | All levels |

**Claim.** If none of the three affine maps has a fixed point, there is a simple cycle of length 4, 8, 16 or 32. The group may be infinite. The bound is independent of the 2-primary part in the finite case.

For the application let $A=G'$ be abelian, $y\in HA$ and $1,\bar x,\bar x^2$ distinct in $G/(HA)$. This is the long model $(0,1,2)$ of the paper. Use $M=A/(H\cap A)$ and represent the vertices within level $e$ by $H b x^e$ for $b\in A$. These are distinct between levels, and two representatives at the same level coincide exactly when their classes in $M$ agree. Write $y=a h$ for $a\in A$, $h\in H$. Put $c_e=x^e y x^{-e} y^{-1}\in A$. Then

$$
 H b x^e y=H b c_e a h x^e=H (h^{-1} b c_e a h)x^e.
$$

Conjugation by $h^{-1}$ preserves $A$ and $H\cap A$, so induces a common automorphism $T$. Take $v_e=T([c_e a])$. The identity, $x$ and $y$ edges now realize exactly the indicated edges of the strip, ignoring any $x$ edge out of level two. Properness excludes fixed points. A cycle in the strip is therefore a cycle in the original graph.

## Slope two and the order-five marking

Use levels 0 through 4 on the left and 1 through 5 on the right. Use the identity and increasing matchings wherever both endpoints exist. The third matching from level $e$ goes to level $e+2$ by $t\mapsto Tt+v_e$ for $0\le e\le3$. Here we do not require that the affine maps be fixed-point free.

In $M/(T-I)M$ there are two useful tests. If $v_e$ vanishes, then the affine map has a fixed point and the word `2101` gives a simple 4-cycle, with left levels $e,e+1$ and right levels $e+2,e+1$. If $v_e-v_{e+1}+v_{e+2}$ vanishes for $e\in\{0,1\}$, start at level $e+3$ and use `12021020`. Relative to $e$ the left levels are $3,2,0,1$ and the right levels are $4,2,1,3$. The return is

$$
 t\longmapsto T^{-1}t-v_{e+2}-T^{-1}v_e+v_{e+1}.
$$

The offset belongs to $(T-I)M=(T^{-1}-I)M$, so the return has a fixed point. The displayed levels give simplicity, hence an 8-cycle.

It suffices that $\bar y=\bar x^2$ and the order of $\bar x$ be at least five. On each shore the five levels are distinct in the outer quotient. Use $H b x^e$ and write $y x^{-2}=a h$ with $a\in A$ and $h\in H$. The element $x^e y x^{-e-2}$ equals $c_e a h$ with $c_e\in A$ by abelianization. Thus the same calculation as for slope zero gives $v_e=T([c_e a])$.

This handles the long model $(2,1,7)$. In the small marking $(5,1,1)$ one has $\bar y=\bar x^{-1}$. Multiply the right shore by $x^{-1}$ to obtain marks $x^{-1}, yx^{-1}$, with the second equal to the square of the first in the outer quotient. These marks satisfy the same test.

## Two-row band

Take three levels from 0 through 2 and two rows $r=0,1$. The first two matchings keep the row and act as above. The third matching keeps the level. From row zero it goes to row one by $t\mapsto t+u_e$ and from row one it goes to row zero by $t\mapsto Tt+v_e$. Again the claim needs no fixed-point hypothesis. If $u_e+v_e$ belongs to $(T-I)M$, so does $Tu_e+v_e$. The affine return $t\mapsto Tt+Tu_e+v_e$ then has a fixed point. Starting there on row zero gives the simple 4-cycle `2020`. It uses one vertex on each shore in each row.

In the long model $(0,2,3)$ the six representatives $H b y^r x^e$ lie over six different outer sites. A period equating two sites can first be negated to have nonnegative horizontal component and then reduced modulo $(0,2)$. The width condition and the order of the second mark exclude every nonzero difference. Write $y^2=a h$ with $a\in A$ and $h\in H$. The row-zero move uses $x^e y x^{-e} y^{-1}\in A$ as translation. The row-one move uses $y x^e y x^{-e}=c_e a h$ with $c_e\in A$, giving the common linear part $T$ and offset $v_e=T([c_e a])$.

This argument also treats the small marking $(2,0,3)$. Its residue codes give two independent periods of orders two and three. After exchanging the marks there are exactly three horizontal levels and two rows, and the six sites are distinct. Omitting the final horizontal wrap leaves all the edges used in this proof.

## Proof by integer relations

Read a word starting on the left at a specified level with group coordinate **zero**. Even-numbered steps use a matching forward and odd-numbered ones use its inverse, starting at step zero. A prefix has group coordinate

$$
 \sum_{e,j} c_{e,j} T^j v_e
$$

with integer coefficients and possibly negative exponents. Only label 2 changes this coordinate. For an edge with linear part $T$, the forward step sends $b$ to $Tb+v_e$ and its reverse sends $b$ to $T^{-1}(b-v_e)$. Thus an occurrence with sign $s$ contributes $s T^{j-\mathbf 1_{s<0}}v_e$ where $j$ is the sum of the exponent changes of **later** occurrences within that prefix.

In this formula $e$ denotes the offset index of a forward edge, including when traversed backward. In the band index $u_e$ by $e$ and $v_e$ by $3+e$. A translation-only step in the band adds a signed $u_e$ with **zero** exponent change. It contributes at the sum of later exponent changes with no subtraction even for the inverse. All other label-2 steps change the exponent by their sign.

Represent an equality to zero by a coefficient row. Negating it or shifting every exponent by the same integer preserves the equality in both directions. Normalize each nonempty row to minimum exponent zero and first nonzero coefficient positive in lexicographic order of $(e,j)$. Each offset has a block of columns $(e,j)$ for $0\le j<N$. Take $N=10$ for slope two and $N=8$ otherwise. Exponents are never reduced modulo $N$. For slope two the normalized endpoint is shifted toward the middle of the available columns before checking span. This is another reversible shift.

A node has a list of rows known to vanish. The root has none. The checker reconstructs a word from the node, verifies the levels and the final return, and checks that the normalized endpoint belongs to the **integer** span of the known rows. Thus the walk closes. For simplicity, compare every two pre-step vertices on the same shore, level and row. If a collision occurs, their normalized difference vanishes. Identical normalized rows need only one branch. The checker requires that no such row is formally zero.

For a collision row $f$, adjoin all shifts of $f$ fitting in the blocks. Each vanishes when $f$ does. A child either continues with these relations or gives a conclusion by the following test. Project the relations to one column per offset by summing its coefficients. This gives true relations on the classes of the $v_e$ in $M/(T-I)M$, since $T$ acts trivially there. For the two slopes test the standard basis vectors. If the vector for level $e$ lies in the integer span, then $v_e=(T-I)u$ for some $u$. The map at that level fixes $-u$. At slope zero this is a contradiction. At slope two it gives the 4-cycle above. Also test the two alternating triples of unit vectors for slope two. Either success gives the 8-cycle above. For the band test the sums of the unit vectors at offsets $e,3+e$ for each $e$. Success gives the band 4-cycle.

All other children have strictly smaller indices. If a node has several parents, on each later arrival its initially recorded relations must follow from those on the new branch. Hence induction on the index shows that each node gives a cycle whenever its premises hold. In fact, if no collision occurs the node's word itself supplies the cycle. Otherwise any realized collision supplies the premises of a smaller node or the fixed-point conclusion. The last node is the unconditional root.

## Certificate and replay

Each JSON entry consists of a string and a list. The first digit is the initial level, plus three times the initial row in the band. The remaining digits are matching labels. Children are listed in sorted order of the distinct normalized collision rows, each represented as a tuple of nonzero pairs $((e,j),c_{e,j})$. A child of $-1$ denotes the fixed-point test. Indices start at zero.

I found the words by enumerating paths up to length 16 and pairing paths to equal formal endpoints for length 32. For slope two I also used relabelled literal words of length 32 from the original [order-five data](../../research/erdos-gyarfas/dipole-linear-c3/metabelian-witness/long-marked-reduction/order-five/tapes.json), exchanging labels 0 and 1 and reversing the order of the levels. The search chose words with few remaining branches after the fixed-point test. The verifier below works from the recorded words alone. Its integer elimination repeatedly chooses the smallest nonzero absolute entry in the leading column and subtracts integer multiples of that row. A nonzero remainder decreases the pivot. Otherwise it saves the pivot and continues in later columns. This preserves the integer span at every step. Membership requires exact divisibility throughout. No division in $M$ is used.

| Model and data | Words of lengths 4, 8, 16, 32 | Nodes | Branches | Fixed-point tests |
| --- | --- | ---: | ---: | ---: |
| [Slope zero](slope-zero.json) | 168, 172, 423, 75 | 838 | 4,930 | 3,248 |
| [Slope two](slope-two.json) | 0, 18, 101, 52 | 171 | 881 | 676 |
| [Two rows](two-rows.json) | 0, 40, 243, 64 | 347 | 1,239 | 860 |

The SHA-256 digests in table order are

```text
fdb7f8fd0d2f590c9ebd1d1a3c3d18ff0a96109f15c755e18929d6709e789579
ea9e574913e9692752e78bf733fe068c2e2f9cca403db7ca2bf56becc078f64d
114f8483187e712027f7e8076a0a76831ac95e518ba93245e20d79e48b69cafe
```

The same verifier handles all three cases. Run it with Python 3.10 or newer with assertions enabled in this directory, supplying one of `slope-zero`, `slope-two` or `two-rows` as the first argument.

```python
import json
import sys
from itertools import combinations
from collections import Counter
from pathlib import Path

model = sys.argv[1]
N = 10 if model == "slope-two" else 8
lamps = {"slope-zero": 3, "slope-two": 4, "two-rows": 6}[model]
def units():
    if model == "slope-two":
        yield [1,-1,1,0]
        yield [0,1,-1,1]
    for e in range(3 if model == "two-rows" else lamps):
        yield [int(i == e or (model == "two-rows" and i == e+3))
               for i in range(lamps)]

chart = json.loads(Path(model + ".json").read_text())
seen = {}
stats = Counter()

def minus(x, y, k=1):
    return [a - k*b for a, b in zip(x, y, strict=True)]

def basis(rows):
    rows = [row for row in rows if any(row)]
    pivots = []
    while rows:
        i = min(j for row in rows for j, x in enumerate(row) if x)
        p = min((row for row in rows if row[i]), key=lambda row: abs(row[i]))
        if p[i] < 0:
            p = [-a for a in p]
        rows = [minus(row, p, row[i] // p[i]) for row in rows]
        rows = [row for row in rows if any(row)]
        if any(row[i] for row in rows):
            rows.append(p)
        else:
            pivots.append((i, p))
    return pivots

def follows(B, x):
    for i, p in B:
        if not x[i]:
            continue
        q, r = divmod(x[i], p[i])
        if r:
            return False
        x = minus(x, p, q)
    return not any(x)

def evaluate(moves):
    result = Counter()
    j = 0
    for e, sign, exp in reversed(moves):
        result[e, j - int(exp < 0)] += sign
        j += exp
    return result

def normal(form):
    keys = sorted(k for k, a in form.items() if a)
    if not keys:
        return ()
    low = min(j for e, j in keys)
    sign = 1 if form[keys[0]] > 0 else -1
    return tuple(((e, j-low), sign*form[e, j]) for e, j in keys)

def read(code):
    start, *w = map(int, code)
    band = model == "two-rows"
    rise = 2 if model == "slope-two" else 0
    levels = 3 if band else lamps + rise
    row, e = divmod(start, levels)
    assert row in range(2 if band else 1)
    assert len(w) in (4, 8, 16, 32)
    positions = []
    moves = []
    for i, c in enumerate(w):
        assert c in (0, 1, 2) and 0 <= e < levels
        if model == "slope-two":
            assert i % 2 <= e <= 4 + i % 2
        positions.append((i % 2, (e,row), evaluate(moves)))
        s = 1 if i % 2 == 0 else -1
        if c == 1:
            e += s
        if c == 2:
            if band:
                row = 1 - row
                source_row = 1 - row if s == 1 else row
                moves.append((3*source_row + e, s, s*source_row))
            else:
                e += s*rise
                lamp = e - rise if s == 1 else e
                assert 0 <= lamp < lamps
                moves.append((lamp, s, s))
    assert (e,row) == positions[0][1]
    tests = set()
    for p, q in combinations(positions, 2):
        if p[:2] == q[:2]:
            diff = p[2].copy()
            diff.subtract(q[2])
            tests.add(normal(diff))
    assert () not in tests
    return normal(evaluate(moves)), sorted(tests)

def dense(form, h=0):
    x = [0]*(lamps*N)
    for (e, j), a in form:
        assert 0 <= j+h < N
        x[N*e + j+h] += a
    return x

def project(x):
    return [sum(x[i:i+N]) for i in range(0, lamps*N, N)]

def check(i, rows):
    B = basis(rows)
    if i in seen:
        assert all(follows(B, x) for x in seen[i])
        return
    seen[i] = [p for _, p in B]
    code, children = chart[i]
    stats[len(code)-1] += 1
    end, tests = read(code)
    h = 0
    if model == "slope-two" and end:
        h = (N - max(j for (e, j), a in end)) // 2
    assert follows(B, dense(end, h))
    for form, child in zip(tests, children, strict=True):
        extra = [dense(form, h) for h in range(N-max(j for (e, j), a in form))]
        assert extra
        if child == -1:
            C = basis([project(x) for x in seen[i] + extra[:1]])
            assert any(follows(C, u) for u in units())
            stats["fixed"] += 1
        else:
            assert 0 <= child < i
            check(child, seen[i] + extra)

check(len(chart)-1, [])
assert len(seen) == len(chart)
sizes = {"slope-zero": (838, 4930, 3248), "slope-two": (171, 881, 676),
         "two-rows": (347, 1239, 860)}
assert (len(chart), sum(len(ch) for _, ch in chart), stats["fixed"]) == sizes[model]
print(model, len(seen), stats)
```

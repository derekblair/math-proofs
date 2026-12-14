# Three levels suffice at slope zero

This supplement to [Dyadic cycles in Schreier dipoles](paper.pdf) treats one of the three long models in the Lean reduction. It gives a separate computer-assisted proof, with [complete certificate](slope-zero.json) and verifier below. The result is outside the Lean development.

## A uniform bound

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

## Proof by integer relations

Read a word starting on the left at a specified level with group coordinate **zero**. Even-numbered steps use a matching forward and odd-numbered ones use its inverse, starting at step zero. A prefix has group coordinate

$$
 \sum_{e,j} c_{e,j} T^j v_e
$$

with integer coefficients and possibly negative exponents. Only label 2 changes this coordinate. Its forward step sends $b$ to $Tb+v_e$ and its reverse sends $b$ to $T^{-1}(b-v_e)$. Thus an occurrence with sign $s$ contributes $s T^{j-\mathbf 1_{s<0}}v_e$ where $j$ is the sum of the signs of **later** occurrences within that prefix.

Represent an equality to zero by a coefficient row. Negating it or shifting every exponent by the same integer preserves the equality in both directions. Normalize each nonempty row to minimum exponent zero and first nonzero coefficient positive in lexicographic order of $(e,j)$. The certificate needs just the 24 columns $(e,j)$ with $0\le j<8$. Exponents are never reduced modulo eight.

A node has a list of rows known to vanish. The root has none. The checker reconstructs a word from the node, verifies the levels and the final return, and checks that the normalized endpoint belongs to the **integer** span of the known rows. Thus the walk closes. For simplicity, compare every two pre-step vertices on the same shore and level. If a collision occurs, their normalized difference vanishes. Identical normalized rows need only one branch. The checker requires that no such row is formally zero.

For a collision row $f$, adjoin all shifts of $f$ fitting in the 24 columns. Each vanishes when $f$ does. A child either continues with these relations or excludes this collision immediately as follows. Project the relations to three columns by summing coefficients at each level. This gives true relations on the classes of the $v_e$ in $M/(T-I)M$, since $T$ acts trivially there. If one of the three standard basis vectors is in their integer span then $v_e=(T-I)u$ for some $u$. The map at that level fixes $-u$, a contradiction.

All other children have strictly smaller indices. If a node has several parents, on each later arrival its initially recorded relations must follow from those on the new branch. Hence induction on the index shows that each node gives a cycle whenever its premises hold. In fact, if no collision occurs the node's word itself supplies the cycle. Otherwise any realized collision supplies the premises of a smaller node or the fixed-point contradiction. The last node is the unconditional root.

## Certificate and replay

Each JSON entry consists of a string and a list. The first digit is the initial level. The remaining digits are matching labels. Children are listed in sorted order of the distinct normalized collision rows, each represented as a tuple of nonzero pairs $((e,j),c_{e,j})$. A child of $-1$ denotes the fixed-point test. Indices start at zero.

I found the words by enumerating paths up to length 16 and pairing paths to equal formal endpoints for length 32. The search chose words with few remaining branches after the fixed-point test. The verifier below works from the recorded words alone. Its integer elimination repeatedly chooses the smallest nonzero absolute entry in the leading column and subtracts integer multiples of that row. A nonzero remainder decreases the pivot. Otherwise it saves the pivot and continues in later columns. This preserves the integer span at every step. Membership requires exact divisibility throughout. No division in $M$ is used.

The certificate has SHA-256 `fdb7f8fd0d2f590c9ebd1d1a3c3d18ff0a96109f15c755e18929d6709e789579`. The replay reaches all 838 nodes. The counts by length 4, 8, 16 and 32 are 168, 172, 423 and 75 respectively. Of 4,930 collision branches, 3,248 end in the fixed-point test. For reproduction use Python 3.10 or newer with assertions enabled, in this directory.

```python
import json
from itertools import combinations
from collections import Counter
from pathlib import Path

N = 8
chart = json.loads(Path("slope-zero.json").read_text())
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
    for e, sign in reversed(moves):
        result[e, j - int(sign < 0)] += sign
        j += sign
    return result

def normal(form):
    keys = sorted(k for k, a in form.items() if a)
    if not keys:
        return ()
    low = min(j for e, j in keys)
    sign = 1 if form[keys[0]] > 0 else -1
    return tuple(((e, j-low), sign*form[e, j]) for e, j in keys)

def read(code):
    e, *w = map(int, code)
    assert len(w) in (4, 8, 16, 32)
    positions = []
    moves = []
    for i, c in enumerate(w):
        assert c in (0, 1, 2) and 0 <= e <= 2
        positions.append((i % 2, e, evaluate(moves)))
        s = 1 if i % 2 == 0 else -1
        if c == 1:
            e += s
        if c == 2:
            moves.append((e, s))
    assert e == positions[0][1]
    tests = set()
    for p, q in combinations(positions, 2):
        if p[:2] == q[:2]:
            diff = p[2].copy()
            diff.subtract(q[2])
            tests.add(normal(diff))
    assert () not in tests
    return normal(evaluate(moves)), sorted(tests)

def dense(form, h=0):
    x = [0]*(3*N)
    for (e, j), a in form:
        assert 0 <= j+h < N
        x[N*e + j+h] += a
    return x

def project(x):
    return [sum(x[i:i+N]) for i in range(0, 3*N, N)]

def check(i, rows):
    B = basis(rows)
    if i in seen:
        assert all(follows(B, x) for x in seen[i])
        return
    seen[i] = [p for _, p in B]
    code, children = chart[i]
    stats[len(code)-1] += 1
    end, tests = read(code)
    assert follows(B, dense(end))
    for form, child in zip(tests, children, strict=True):
        extra = [dense(form, h) for h in range(N-max(j for (e, j), a in form))]
        assert extra
        if child == -1:
            C = basis([project(x) for x in seen[i] + extra[:1]])
            assert any(follows(C, u) for u in ([1,0,0], [0,1,0], [0,0,1]))
            stats["fixed"] += 1
        else:
            assert 0 <= child < i
            check(child, seen[i] + extra)

check(len(chart)-1, [])
assert len(seen) == len(chart)
print(len(seen), stats)

assert len(chart) == 838 and stats == {4:168, 8:172, 16:423, 32:75, "fixed":3248}
assert sum(len(ch) for _, ch in chart) == 4930
```

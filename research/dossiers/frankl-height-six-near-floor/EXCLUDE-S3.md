# The fourth height-six floor size is impossible

Use the definitions and graph-free reductions in EXCLUDE-NEXT.md.
This is the analogous proof for t=2n+2 (additive slack s=3).
It uses the height-five theorem and, for small cases, the published
ordinary [Vučković–Živković twelve-element theorem](https://ipsitransactions.org/journals/papers/tir/2017jan/p9.pdf)
and [Vaughan triple bound](https://combinatorialpress.com/jcmcc-articles/volume-049/three-sets-in-a-union-closed-family/).
It concludes |F|≥4n+6 after combining the earlier three excluded
sizes. It does not solve height six. This is a paper proof with
a pinned Lean small-arithmetic certificate, not a full Lean
formalization.

As before, apply any ordinary half-threshold theorem to F∪{∅}
to get a strict majority in our original even family. Thus n≥13.
Every member has size≥3. The same height-five partner selection
gives 2(p+q)≤3, hence p+q≤1, with p=N11−(n−1), q=t−f(y).
All staircase-within-cross complements have size≤2 by the
earlier larger-slack lemma, and deficits cancel staircase counts.
The maxima C_y,C_x contain U00 and may be removed in the
complement averages without changing complement counts on U00.

## Cases without a realized large exceptional complement

- p=q=0: original singly counts n+3 each, trim two maxima
  to get n+2 each. The exact f00(z) identity after trimming
  has offset c_z−δ_z−1≤0. Thus W≤2(n+2)<3(n−1)=3|F00|.
- p=0,q=1: trim only the larger x-only fibre, to get
  n+2 rows each; offset c_z−δ_z≤1. Then W≤2(n+2)+n−2=3n+2,
  with d=|F00|=n. Excess≤2 is impossible by the elementary
  low-excess lemma in EXCLUDE-FLOOR.md.
- p=1,q=0: |F11|=|F00|=n, with one extra C=U\B in F11,
  b=|B|. Trim both maxima, leaving R=n+1 in each single
  fibre. The untrimmed singly count is denoted r=n+2.
  As in EXCLUDE-NEXT.md, f00(z)≤R α_zβ_z+[z∈B] for trimmed
  marginal probabilities on U00. If no cross intersection
  exceeds size two, W≤2R+b≤3n, so all F00 would be triples,
  impossible by union closure and distinctness.

## The realized block, and the attached branch

We may assume the unique exceptional b≥3 is realized. Inherit
the notation and proofs from EXCLUDE-NEXT.md: d0 is the number
of F00 sets avoiding B; their subfamily has height≤2, with
weight ≥(d0−1)^2 when d0>0, and d0≤n−b−1.
The two rectangle sides within C have counts u,v, and
all their cross unions are C. Their varying ground supports
P_X,P_Y are disjoint. Since U00 meets B, the trimmed maxima
are not in the rectangle, so u,v≤R. All nonempty B-traces
in the three fibres are full or omit a principal M_a of
size at most two. The trimmed bounds become

    W ≤ 2R+b+(b−2)uv/R,   W_out ≤ 2R−2uv/R.             (1)

Here W_out is weight outside B over all F00. For G meeting B,
the join map may hit a trimmed-away maximum and therefore
g_X=|P_X∩G| satisfies u≤(r−u)2^g_X with the ORIGINAL r;
similarly for v,g_Y. Thus g_X+g_Y≤1 implies
u+v≤floor(r/2)+floor(2r/3), ≤7r/6; total g=0 implies u+v≤r.

If B contains a two-element principal closure, the chain
C⊊C_a⊊C_b0⊊U still bounds both rectangle sides by height two.
The variable ground disjointness gives u+v≤n−b. For b≥5,
weight zero on support atoms of attached pairs, one elsewhere.
There are at least w=ceil(b/2) unit positions, and each nonempty
trace omits at most one weighted point. The untrimmed three
fibres contribute at most r+2=n+4 per coordinate of B, so

    (w−1)(n−d0+2r−u−v) ≤ w(r+2).

Here w≥3 implies d0≥n/2+b−2≥n/2+3. But (1) gives
d0≤1+sqrt(2(n+1)), requiring (n+4)^2≤8n+8, impossible.
If instead attached b≤4, (1) gives

    W−3n ≤ 2−(n−b)+(b−2)(n−b)^2/(4(n+1)) < 0

because n≥13, b≤4 and (n−b)/(2(n+1))<1/2.
Thus all attached blocks are excluded.

## Atomic block

Assume every M_a for a∈B is a singleton. In the three
fibres every nonempty B-trace contains ≥b−1 points. The
F00 size n forces height≥3 (height two on n−2 points
permits at most n−1 members), so C_x,C_y each omit at most
two points as in EXCLUDE-NEXT.md. Trimming removes at least
2b−2 B-incidences. The per-coordinate untrimmed 3-fibre
bound is r+2, which becomes aggregate b(n+2)+2 after
trimming. Set S=u+v. Therefore

    (b−1)(3n+2−d0−S) ≤ b(n+2)+2.                       (2)

Vaughan implies E=W−3n≥10 here: on m≥4 top points F00
has ≤floor(2m/3) triples and at most E−(m−3) other
non-top rows, so E≤9 would force
|F00|≤E+4−ceil(m/3)≤11. For m=3 at most one member.
This contradicts |F00|=n≥13.

- b=3: (1) gives E≤6, impossible.
- b=4: (1) and E≥10 give uv≥R(n+4)/2. Thus W_out≤n−2,
  but S≥sqrt(2R(n+4))>7r/6, hence every B-active row
  contributes at least two outside B. Together with
  the avoid-B weight this forces W_out≥2n−3>n−2.
- b≥5: (2) gives S≥7n/4−d0−1. Using u,v≤R,
  uv≥R(S−R), so W_out≤4R−2S≤n/2+2d0+6.
  The avoid-B weight gives (d0−2)^2≤n/2+9 when d0>0
  (the resulting upper bound also holds if d0=0).
  Hence d0≤2+sqrt(n/2+9).

For n≥17 the last bound implies 7n/12>d0+10/3;
at n17 use integer d0≤6, and from n≥18 compare
(7n−64)^2 with 72n+1296. Therefore S>7r/6 and all
B-active rows contribute ≥2 outside. The additive lower bound
is W_out≥2n−3, but n/2+2d0+6<2n−3 at n≥17:
it suffices to square 3n/2−13>2sqrt(n/2+9).
Both square gaps are positive at the stated thresholds
and increasing thereafter.

For n=13..16 we have d0≤6. For each n,d0 use
L=ceil(7n/4−d0−1)≤S. The per-row outside lower bound g
is at least 2 if L>floor(r/2)+floor(2r/3), else at least
1 if L>r, else zero. The following contradicts the
above outside upper bound on all 28 cases, checked
by pinned Lean in **S3Arithmetic.lean**, theorem
`FranklNextFloor.s3_atomic_small` with no axioms:

    n+4d0+12 < 2[(d0−1)_+² + (n−d0)g].

Thus t=2n+2 is also excluded. For t≥2n+3 the partner can
have more than one exceptional both-containing complement,
so this single-block argument cannot simply be iterated.

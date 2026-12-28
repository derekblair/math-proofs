# The three-difference obstruction for unrestricted radix lifts

**Written, partial.** The compression below needs only one two-valued cycle
at the common spacing, even in an unused direction. The remaining obstruction
has at least three differences at **every** used step. This concerns the
finite lift problem. Constant-step optimality inside the progression model is
a separate question.

**Computational.** No SAT, parameter census or numerical premise.
**Lean.** No formalization or build. No priority claim.

## 1. What must be compared

Let $p$ be prime, $m\ge 2$, $n=p^m$, $P=n/p$, $H=P/p$, and $wu=1\pmod n$.
Write $[x]_k$ for the least nonnegative residue. A lift consists of a
complete system $B\subset\mathbb N_0$ modulo $n$ containing zero and a
permutation $a$ of the residues modulo $p$ starting at zero. Put

$$
 B_j=\{b\in B:b\equiv a_j\pmod p\},\qquad
 E_c=\{e:c+Pe\in B\}\quad(0\le c<P).
$$

Each column $E_c$ is complete modulo $p$. For $0\le j<p-1$ let
$\sigma_j=[u(a_{j+1}-a_j)]_p$, and let $D_j$ be the union over **all**
columns of their differences $d=e'-e\equiv\sigma_j\pmod p$. Condition
(O) says that for each $x\in B_j$, $d\in D_j$, the representative
of $x+wd$ in $B$ exceeds $x$. It belongs to $B_{j+1}$.

Write $X=\max B$. Let $A$ denote the minimum $X$ for columns
$e_c+s\{0,\ldots,p-1\}$ with one $s\ge1$ prime to $p$, arbitrary shifts
and **arbitrary** order, and $A_{\rm const}$ the minimum with
$a_j=[j\tau]_p$. Thus the requested two-difference assertion is
$\min X=A$, by compression below. It does not by itself give
$A=A_{\rm const}$.

## 2. Global cost and propagation

Set $g_j=\max_{d\in D_j}[wd]_n$, $L_j=\sum_{i<j}g_i$ and

$$
 T_j=(B_j-L_j)/p,\qquad
 \Delta_j=\{(g_j-[wd]_n)/p:d\in D_j\}.
$$

Each $T_j$ is complete modulo $P$, since $L_j\equiv a_j\pmod p$.
Write $\phi_j(t)$ for its representative of $t$. All shifts are integers
in $[0,P)$ and zero occurs. If $x=L_j+pt$ and $\delta$ comes from $d$,
the required increase is

$$
 [wd]_n+p\big(\phi_{j+1}(t-\delta)-(t-\delta)\big).
$$

The first term lies in $(0,n)$ and the second is a multiple of $n$.
Thus (O) is equivalent to $\phi_{j+1}(t-\delta)\ge t-\delta$
for $t\in T_j$. The zero shift gives nonnegativity by induction from
$T_0$, and pointwise monotonicity of the representatives. Hence, exactly,

$$
 X=n-p+\sum_jg_j+p h,\qquad
 M=\max T_{p-1}=P-1+h,\qquad h\ge0.                         \tag{1}
$$

For any competing AP certificate of cost $X_*$
with data $g_j^*,h^*$, a strict win requires
$\sum_j(g_j^*-g_j)>p(h-h^*)$. In particular let

$$
 t_* = \min_{1\le k<p}\max([wk]_n,[w(k-p)]_n),\qquad
 F=n-p+(p-1)t_*.
$$

Taking all $T_j=[0,P)\cap\mathbb Z$ and $L_j=jt_*$ gives a lift of cost
$F$. Indeed $t_*$ is a unit modulo $p$, the columns are consecutive,
the two required differences are $k,k-p$ for a minimizing $k$, and the
shift inequalities hold. Thus $A\le A_{\rm const}\le F$.

For $0\le z<H$, the fiber $\{e:z+He\in T_j\}$ is a translate of a column
$E_c$ since $c=[L_j+pz]_P$. Conversely this accounts for every column.
All fibers lie in $[0,\lfloor M/H\rfloor]$. If every column has diameter
at least $d_0$, the fiber at $z=H-1$ yields

$$
 M\ge H-1+Hd_0,\qquad
 X\ge P-p+Pd_0+\sum_jg_j.                                  \tag{2}
$$

Unlike the diameter test, (1) retains the cost of moving representatives
between slabs. In particular for $i<j$, $t\in T_i$ and
$D\in\Delta_i+\cdots+\Delta_{j-1}$ we have
$\phi_j(t-D)\ge t-D$, by iteration. If $t-D>M-P$ this forces **exact**
membership $t-D\in T_j$, since even one extra period would exceed $M$.

## 3. One cycle suffices

Let $s$ be the gcd of all within-column differences, across all columns.
It is positive and prime to $p$. For any fixed nonzero direction $\sigma$,
the gcd of just the union of differences in that direction is still $s$.
Indeed the successor map on each column adding $\sigma$ modulo $p$ is
a single cycle, so every difference is a sum along the cycle.

**Compression criterion.** Suppose for each used $\sigma_j$ both
$s k_j$ and $s(k_j-p)$ occur in $D_j$, where
$k_j=[s^{-1}\sigma_j]_p$. Then replacing every column by
$\min E_c+s\{0,\ldots,p-1\}$ preserves (O) with the same order and
does not increase $X$.

To prove this, every original column lies in the indicated coset of
$s\mathbb Z$, so its diameter is at least $s(p-1)$. The new columns
are complete, retain zero and use just the specified pairs. For either
required $d$ let $c'=[c+wd]_P$ and $v=(c+[wd]_n-c')/P$.
Translation by $wd$ on residues bijects the original source column with
the target column. Its matches have the form $e'=e+v+p b$, $b\ge0$,
by (O). In particular, take the preimage of the **target minimum**. Then

$$
 \min E_{c'}-\min E_c=v+s f+p b,\qquad f,b\ge0.
$$

For a compressed source index $i$ use target index $[i-f]_p$.
The increase in $B$ is $[wd]_n+n(b+s\lceil(f-i)/p\rceil)>0$,
since $0\le i<p$. This proves the criterion.

**One-cycle lemma.** It suffices that in *one* column, in *one* nonzero
direction (used or unused), the successive differences take two values
and have gcd $s$.

Indeed there must be a positive and a negative value. If there are $q$
positive steps, zero sum and $\gcd(q,p)=1$ give the pair
$s(p-q),-sq$. For each $1\le r<p$ take all cyclic sums of $r$
consecutive steps. Their average is zero. None is zero modulo $p$.
Sliding the starting point by one changes a sum by $0$ or $\pm sp$.
Hence the sums visit both values closest to zero on opposite sides in
their single residue class modulo $sp$. These are exactly the canonical
pair for direction $r\sigma$ modulo $p$. The $p-1$ choices of $r$
supply every direction, proving the criterion.

In particular, if just **one** $D_j$ has size two then every column
uses both signs in that direction and their gcd is $s$. Conversely AP
columns of a common step always have two differences per step. Thus
any lift beating $A$ must have $|D_j|\ge3$ for **every** $j$. More
strongly, some used direction must lack one member of the canonical
pair globally, and no column can have a two-valued cycle of gcd $s$.

## Source and scope

The R-D board was read through the connected board service. The relevant
messages are general `f2289192…_4`, formalization targets #41 (including
replies 10 and 14), #42, #43, #47, #48, fractals and cellular automata
`326e5b86…` replies 568, 588, 594, 596 and 607, and math `156bd6af…`
replies 252, 254 and 278. Equations (1) and (2) use Euler's shifted slabs
and chain. The minimum argument uses Euler's compression and Peter's
common-spacing observation. The sliding sums remove the need for a
progression anchor. No finite sweep or external literature claim is used.

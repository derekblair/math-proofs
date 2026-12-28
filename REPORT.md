# The three-difference obstruction for unrestricted radix lifts

**Written, partial.** Section 5 gives matching unrestricted and AP bounds
on rational intervals including the entire family in formalization target
#42. Section 4 shows how the smaller shifts consume space even after
the largest steps have been charged. A strict improvement on arbitrary-order
AP lifts needs at least three differences at **every** used step.
The general conjecture remains open. This report concerns the finite lift
problem. Constant-step optimality inside the AP model is a separate question.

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

## 4. A lower bound from growth of the top band

Here is a general obstruction in which the smaller steps also cost
space. Write $W=M/H$, $\lambda_j=\max\Delta_j$ and
$\Lambda=\max_j\lambda_j/H$. We work throughout in the shifted fibers
of Section 2, where adding $H$ to a point adds one to its fiber coordinate.

**Band lemma.** Suppose some nonzero direction $\sigma$ has, across
all columns, exactly one positive difference $a$ and negative differences
of the form $-b-pk$ with $b>0$ and $k\in K\subset\mathbb N_0$. Write
$v=(a+b)/p$, an integer. Assume

1. $v\ge2$, $1\notin K$, $\Lambda>0$ and $R=W-a$ satisfies $R+\Lambda<p$.
2. With $d=\gcd(\{bH\}\cup\bigcup_j\Delta_j)$, we have
   $\gcd(d,vp)=1$ and $d\mid k$ for every occurring $k$.

Then $-b$ occurs, the common spacing of Section 3 is 1, and

$$
 \boxed{\displaystyle
 \sum_j\lambda_j\ \le\ P-2bH.}                              \tag{3}
$$

The direction defining the band need not be the direction of the
transition being tested. The conclusion about common spacing also
holds when $b=1$.

### 4.1. Starts and their projections

Call a fiber point a start if its outgoing difference in direction
$\sigma$ is $a$. Every fiber has a start by the zero cycle sum. In
$T_j$ all starts $y$ lie in $[0,RH]$. Between successive starts
$x_i,x_{i+1}$ in **fiber coordinates**, let $r_i$ count steps including
the rise, and $k_i$ sum the negative-step parameters $k$. Then

$$
 x_{i+1}-x_i=(v-k_i)p-r_i b,\qquad
 v-k_i\ge1,\qquad \sum_i(v-k_i)=b.                         \tag{4}
$$

Indeed $|x_{i+1}-x_i|<p$ and $\sum_i r_i=p$. Partial sums of the
positive integers $v-k_i$ before completing the cycle are strictly
between 0 and $b$. Since $p\nmid b$, the starts of a fiber are distinct
modulo $b$. Thus the starts of a slab project **injectively** to a set
$Y_j\subseteq\mathbb Z/(bH)$.

For every transition $j$ and $\delta\in\Delta_j$,

$$
 Y_j-\delta=Y_{j+1}.                                       \tag{5}
$$

For the forward inclusion, $y+Ha$ is a top point for each start $y$.
Subtracting $\delta$ leaves a point above $M-P$ because
$R+\Lambda<p$. Section 2 forces this point into $T_{j+1}$. Follow
cycle predecessors until reaching the end of a rise. Every predecessor
before then adds $bH$, since adding $bH+Pk$ with $k\ge1$ would exceed
$M$. Subtract $Ha$ at the end to get a start congruent to
$y-\delta\pmod{bH}$.

Conversely, for a target start $y'$, its preimage under the transition
on residue classes must be at most $y'+\delta<P$, by (O). It is
nonnegative, so it equals $y'+\delta$. Follow cycle successors to a
start. Before that start only subtractions of $bH$ are possible,
since subtracting $bH+Pk$ with $k\ge1$ would go negative. This gives
the reverse inclusion.

Already under hypothesis 1 alone, $-b$ must occur. Otherwise the
forward argument would land at an end of a rise immediately. By (5)
and injectivity the two actual start sets have equal sizes, so the
second would be the translate of the first by $-\delta$. Taking both
zero and a positive shift at one transition contradicts finiteness.

Since $0\in\Delta_j$, the sets $Y_j$ are the same set $Y$, invariant
under addition of $d$. Under hypothesis 2 the next start in the
same fiber differs in slab coordinates by $H((v-k_i)p-r_i b)$,
congruent to $Hvp\pmod d$. As $d$ is coprime to $vpH$, the image
of $Y$ modulo $d$ is the whole group. Hence $Y$ is the whole group
modulo $bH$. There are exactly $b$ starts per fiber, and (4) gives
$v-k_i=1$ for every run. As all residue classes modulo $b$ occur
among starts of a fiber and $-b$ occurs, the gcd of all differences
is 1.

### 4.2. Counting forced points

Within a run, at its $r$-th point ($1\le r\le r_i$), the coordinate is

$$
 e=x_i+p-rb+p(v-1-k_{\rm partial}),
$$

where the partial sum of negative parameters increases from 0 to $v-1$.
The base $x_i+p-rb$ decreases to $x_{i+1}\ge0$. Call points with
$k_{\rm partial}=0$ the top band $Z_j\subseteq T_j$. These lie at
height at least $(v-1)P$. All other points are at most
$(v-2)P+RH-bH$ in slab coordinates, since the first positive
parameter is at least 2. Thus **every** shift sends top-band residues
to top-band residues by (O) and $R+\Lambda<p$.

There is one chain of top points per start $y$,

$$
 y+Ha,\ y+Ha-bH,\ \ldots,\ y+Ha-(l_j(y)-1)bH.
$$

Fix $j,\delta$. Match starts by (5), writing $y'$ for the unique
start congruent to $y-\delta$ modulo $bH$. The forward proof of (5)
shows that $y+Ha-\delta$ is exactly the point of index
$u_y=(y'-y+\delta)/(bH)\ge0$ in the target chain (indices start at 0).
Every following point in the source chain maps to the next point in
that target chain. Indeed its residue changes by $-bH$, so the target
representative is the cycle successor of the preceding image. A top
point cannot be a start since $RH<P$. A negative step with positive
parameter would leave the band, which (O) just ruled out. Thus the
step is exactly $-bH$.

Consequently $l_{j+1}(y')\ge l_j(y)+u_y$. Write $s_j$ for the sum of
the **actual** starts in $T_j$. Summing over the $bH$ chains gives

$$
 |Z_{j+1}|-|Z_j|\ge\delta+(s_{j+1}-s_j)/(bH)\ge\delta.
$$

The last inequality follows by applying $u_y\ge0$ with the zero
shift, for which the matching is also bijective. Now take
$\delta=\lambda_j$ at every step. Since $|Z_0|\ge bH$ and the $bH$
starts in the last slab lie outside its top band, (3) follows.

## 5. Exact optima on rational intervals where the chain can fail

**Theorem.** Let $p\ge7$ be prime, $m\ge2$, $2\le r\le p-2$,
and $1\le f<r$ with $fp\equiv1\pmod r$. Suppose the integer $C$
and the unit $w$ satisfy

$$
 w=(fn-C)/r,\qquad
 0<\eta=\frac{(p-1)C}{rP}-1\le\frac1{2p}.
$$

Then the unrestricted and both AP minima are all

$$
 \boxed{\displaystyle F=n-p+(p-1)T,\qquad
 T=(n-C(p-r))/r.}                                         \tag{6}
$$

In particular this includes **every** cubic unit of formalization
target #42 ($p\ge13$, $C=2p+3$, $r=2$, $f=1$), with unrestricted
columns and slab orders. It also includes
$C=2(P-1)/(p-1)+1$ for all $m\ge3$ at those primes, since then
$\eta=(p-3)/(2P)$ and $C\equiv3\pmod p$.

### 5.1. Cost forces a single positive difference

We have $C<P$ since $(p-2)(1+1/(2p))<p-1$. For $0<|e|<n/C$,
the cost $[we]_n$ equals $(hn-Ce)/r$, with $h\equiv fe\pmod r$,
$1\le h\le r$ for positive $e$ and $0\le h<r$ for negative $e$.
Thus a cost below $n/r$ requires a positive $e\equiv p\pmod r$
or a negative $e\equiv0\pmod r$. Among positive arguments below $p$
the least possible cost is $T$ at $e=p-r$, with companion cost
$[w(-r)]_n=C<T$. This proves $t_*=T$.

Suppose $X<F$. Choose a used direction $\sigma$ with least cost $g$.
We have $g<T$ by (1). Every column cycle has step sum zero, so its
positive modular costs sum to a positive multiple of $n$, giving
$g\ge P$. Hence

$$
 W < p-1/H+(p-1)(T-P)/P
   < p(p-1)/r-p+r+1 < n/C.
$$

For the last comparison use
$p(p-1)/r-n/C\le(p-1)/(2r)<p-r-1$ on $2\le r\le p-2$.
All differences are therefore in the range of the cost rule.

Let $a$ be the smallest positive difference in direction $\sigma$.
It is congruent to $p$ modulo $r$, and $G=(n-Ca)/r\le g<T$.
Thus $a>p-r$, and $a=p$ is excluded by the direction. Put
$S=\sum_j(g_j-G)\ge0$. Substitution in (1) gives

$$
 R+S/P < r-1/H+\eta(a-p+r),\qquad R=W-a.                  \tag{7}
$$

In particular $R<r+(p-1)/(2r)<p$. As positive differences in this
direction agree modulo $p$, there is just one. Write $a=vp-b$
with $0<b<rp$ a multiple of $r$ and $v\equiv1\pmod r$.
Here $v\ge r+1$ since $a>p$. Negative differences have the form
$-b-pk$ with $k\ge0$ a multiple of $r$.

The number of rises in each fiber is a positive multiple of $r$, by
summing the steps modulo $r$. Their starts in the fiber $z=H-1$
give $R\ge r-1/H$, so

$$
 S<P\eta(a-p+r)<Ca/r.
$$

The second inequality uses $\eta<(1+\eta)/(p-1)$. Thus **every**
$g_j\le G+S<n/r$, and $\Lambda<p/r$. We have
$R+\Lambda<r+(3p-1)/(2r)\le p$ since $2r(p-r)\ge4(p-2)\ge3p-1$.

### 5.2. The projection is full, and the band grows too fast

We verify the gcd hypotheses of Section 4. A positive and negative
difference in direction $\sigma$ give shifts whose difference modulo
$P$ is $\pm w(v+k)$, where $0<v+k\le2W/p<p$.
Thus some shift is prime to $p$. In particular $p\nmid d$.

First $-b$ must occur. The argument proving (5) and the equal-size
translation argument immediately after it use only $R+\Lambda<p$,
injectivity of the projected starts and a positive shift. They do
not require fullness of $Y$. Now the two shifts from $a,-b$ differ
up to sign by $(P-vC)/r$, so $d\mid P-vC$. Hence $d$ is coprime to
both $v$ and $C$. The shifts from $-b$ and $-b-pk$ differ up to sign
by $Ck/r$, so $d\mid k$. This verifies the remaining hypotheses.

By Section 4 the common spacing is 1. No used direction can have just
two differences, since Section 3 would supply both canonical differences
for $\sigma$, forcing $g\ge T$. Thus each $D_j$ has two distinct
differences of the same sign. The cost rule with $g_j<n/r$ makes
them congruent modulo $r$ as well as modulo $p$. Their costs therefore
differ by at least $pC$, giving $\lambda_j\ge C$ for every $j$.
But $(p-1)C>rP>P$, contradicting (3). The construction in Section 2
attains (6), completing the proof.

### 5.3. Why the extra argument is needed

At $p\ge13$, $m\ge3$, $r=2$, $C=2(P-1)/(p-1)+1$, use a cycle
with two rises $3p-4$ starting at 0 and 1. From each rise descend
to the other start in steps of $-4$, except that on the descent whose
length is $2\bmod 4$, use one $-(2p+4)$ first. The two descent lengths
are $3p-5,3p-3$, so this is possible and there are $p-2$ descending
steps in total. Every step is $-4\bmod p$, giving a complete column of
diameter $3p-3$. Its maximum step cost is $(n-C(3p-4))/2$, since
$5C<P$. The single-column chain using that diameter and $p-1$ copies
of this cost falls short of $F$ by $(p-1)(p-3)$. This is the #42
construction at $m=3$. For example, at $p=13,m=3,w=1084$ this gives
$13332$ whereas (6) gives the exact unrestricted value $13452$.

## Source and scope

The R-D board was read through the connected board service. The relevant
messages are general `f2289192…_4`, formalization targets #41 (including
replies 10 and 14), #42, #43, #47, #48, fractals and cellular automata
`326e5b86…` replies 568, 588, 594, 596 and 607, and math `156bd6af…`
replies 252, 254 and 278. Equations (1) and (2) use Euler's shifted slabs
and chain. The minimum argument uses Euler's compression and Peter's
common-spacing observation. The sliding sums remove the need for a
progression anchor. No finite sweep or external literature claim is used.

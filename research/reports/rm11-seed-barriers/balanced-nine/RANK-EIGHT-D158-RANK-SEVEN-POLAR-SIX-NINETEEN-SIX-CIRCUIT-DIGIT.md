# The last nineteen-singleton exterior cannot have a balanced restricted digit

In the 33-site, seven-dimensional, restricted-polar-rank-six
branch of the balanced nine-variable nonlinearity problem,
assume nineteen singleton sites. The
[four-cell exclusion](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-FOUR-CELL-EXCLUSION.md)
leaves a six-point affine circuit of nonorigin singletons outside
the exterior affine six-plane $C$. This note proves that the
restricted quadratic is zero on its radical, hence has weight 56,
and the outside doubleton count is 3, 5, or 7.
No exclusion of these same-digit placements is claimed.

Let $b$ be the radical direction and $d$ the number of
doubletons outside $C$. The singleton XOR in this circuit is
zero; its evaluations have even weight. If $C$ contains the
origin, a shear puts the outside circuit through tangent zero.
If $C$ omits the origin, the origin is an additional singleton
on the sheet containing the circuit. This follows from the
[energy saturation](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-NINETEEN-OUTSIDE-SHAPES.md)
at six nonorigin outside sites. The projected Walsh values at
$b$ are $21-4d$ and $-19+4d$, respectively. If $q_U(b)=1$,
the only options are $d=4,6$.

Write $A_{\rm out}(y)$ for the tangent Walsh transform of the
singletons outside $C$, and $W_D(y)$ for that of the $d$ outside
doubletons. At a nonzero tangent frequency, if the lifted digits
differ, the bounds on the weighted outside transform
$A_{\rm out}+2W_D$ are $[-6,6]$ when $C$ contains the origin
(the half-difference), and $[-5,7]$ otherwise (the half-sum).
These are obtained simply by taking half the differences or
sums between the palettes $\{-7,1,9\}$ and $\{-3,5\}$.

## Four outside doubletons

First let $C$ contain the origin. Then $A_{\rm out}=6-2j$
where $j$ is the cut size of the six-point affine circuit,
and $j$ can only be 0, 2, or 4 because the cut is even and
the circuit contains tangent zero. At any nonzero frequency
where $W_D=4$, the paired bound requires $j=4$.
At any frequency where $W_D=-4$ it requires $j\le2$.

If instead $C$ omits the origin, then $A_{\rm out}=7-2j$,
now with the origin contributing the extra one. The paired
bounds require $j\ge4$ when $W_D=4$ and $j\le2$ when
$W_D=-4$. Thus in both placements the same two loose
constraints apply.

Let $Z$ be the linear annihilator of the four doubletons.
Its evaluation on the six circuit locations is injective:
every nonzero element has cut weight at least four. A binary
length-six linear space of minimum nonzero weight four
has dimension at most two. Indeed, if its dimension is $k$,
the sum of the weights of its words is at most
$6\cdot2^{k-1}$ and at least $4(2^k-1)$, which forbids
$k\ge3$. Since four points give $\dim Z\ge2$, equality
holds and the four doubletons are independent.

The frequencies evaluating to one on all four doubletons
therefore form a four-element coset of $Z$. Their circuit
words all have weight at most two, and pairwise differences
of weight at least four. There cannot be a zero word.
The four words must each have weight two and be pairwise
disjoint, impossible in six positions.

## Six outside doubletons

When $C$ contains the origin, $W_D=6$ is impossible at
any nonzero frequency by the paired bound. Thus the six
doubletons form a linear basis. Their all-one evaluation
frequency $y_*$ has $W_D=-6$, which requires $A_{\rm out}=6$,
so $y_*$ annihilates the circuit through tangent zero.
For each dual basis frequency $y_i$, the value $W_D=4$
requires $A_{\rm out}=-2$. The companion $y_i+y_*$
has the same singleton transform but $W_D=-4$, in
contradiction with the paired bound.

When $C$ omits the origin, write the outside singleton
transform as $1+\chi_t(y)W_{A_0}(y)$, where the circuit
$A_0$ has been translated into its linear direction span
and contains tangent zero. A nonzero frequency with
$W_D=6$ must annihilate that direction span and satisfy
$\chi_t(y)=-1$. Hence these nonzero frequencies form at
most one point of the doubleton annihilator, and the six
doubletons have linear rank at least five.

At rank six they form a basis. Their all-one evaluation
frequency $y_*$ must annihilate the circuit direction
span with $\chi_t(y_*)=1$ (it has $W_D=-6$).
Adding it preserves the singleton transform. A dual
basis frequency $y_i$ has $W_D=4$, requiring the singleton
transform to be at most $-1$; its companion has $W_D=-4$,
requiring that same transform to be at least 3. Impossible.

At rank five let $z$ be the nonzero doubleton annihilator.
It annihilates the circuit's directions and has $\chi_t(z)=-1$.
The singleton transforms at $y$ and $y+z$ sum to two,
while their doubleton transforms coincide. This immediately
forbids any frequency with $W_D=4$ or $-4$, since both
singleton transforms would have to be at most $-1$ or
both at least 3, respectively. It also forbids an all-one
doubleton evaluation: $W_D=-6$ would require each singleton
transform to be at least 7. Therefore the unique linear
relation on the six doubletons has odd support. For an
index in that relation, the complement of its unit word
is a valid evaluation and has Walsh value $-4$, a
contradiction.

We have excluded both $d=4$ and $d=6$ when $q_U(b)=1$.
For $q_U(b)=0$ the only possible $d$ are 3, 5 and 7.
The moment equations exclude the negative quadratic type
of weight 72 at nineteen singletons with the occupied
origin, so only weight 56 remains.

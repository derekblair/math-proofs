# Excluding restricted polar rank six in the seven-dimensional minimum-span branch

In the weight-136, rank-eight, half-distance-158, 33-site,
minimum-cut-twelve reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
a seven-dimensional minimum span cannot have restricted polar
rank six. This finishes one branch, using a paper argument
and the linked exact finite replays. It is not yet Lean-verified
and is not a solution to the original problem.

The [fifteen-singleton exclusion](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-FIFTEEN-EXCLUSION.md)
leaves $s\le13$, with $s$ odd. Let $g_0$ be the
weight of the seven-dimensional quadratic digit, $v$ the
number of off-zero unsigned Walsh values equal to one, and
$n_0\in\{0,1,2\}$ the origin multiplicity. There are
$(33-s)/2$ doubletons. On each off-zero frequency the square
of the unsigned Walsh value minus one is 64 for digit zero
except at the $v$ ones, and 16 for digit one.
Parseval and the Walsh sum give
[
64(127-g_0-v)+16g_0
=128(66-s)-33^2-2(128n_0-33)+127 .
]
In particular $4v=36+8s+16n_0-3g_0$. With polar rank six,
$g_0\in\{56,64,72\}$, so the only remaining possible
values are $s=13,n_0=2,g_0=56,v=1$. The origin is a
doubleton and the radical digit is zero.

Write $S=(X+\delta_0)|_{\overline C}$ as before. Since
zero is not a singleton, its nonzero coefficients are all
units. The thirteen singletons cost at least $13\cdot8$
above the 64 baseline. If zero belongs to $C$, each unit cell
of $S$ costs eight additional units, giving at most eleven
cells. If zero is not in $C$, its cell costs 16 above the
baseline and all other outside cells cost eight additional
units, giving at most ten cells including zero.
Parity and the allowed spectrum $\{0,\pm4\}$ again give
only 0, 4, 6, 8, 10 cells.

The outside obstructions at fifteen depend on mass 33,
the marked origin, the exterior support size, and the bound
$v\le5$, not on the interior counts. Their application
at thirteen is as follows.

- With zero cells, zero must belong to $C$ and the radical
  partner has unsigned value $33-4d$. As there are ten
  doubletons, the counts are 6, 8, or now 10. Six and eight
  are excluded by the earlier argument. Ten is excluded
  separately: all ten doubletons would be outside, and their
  tangent transform away from zero has magnitude at most
  four (at most two on the digit-one frequencies). The
  following elementary bound suffices for the ten-point case.
- With four or six cells, the ordinary placements use the
  same outside count menus and lower bounds on ones as at
  fifteen; the exceptional placement is again a doubleton at
  zero and has the same shifted menus. The outside
  obstructions therefore still apply.
- With eight cells, the old eight-cell replay applies exactly
  as in the fifteen-singleton reduction, including the
  marked-origin shift if $C$ omits zero.
- With ten cells, remove zero from the outside doubleton
  set if $C$ omits it, and call the remaining count $d$.
  The centered value is $W_A+2W_D$ with $|A|=10$ and
  $D\cap A=\varnothing$; when $C$ omits zero its actual
  mean is this value plus one. The radical value is $13-4d$
  or $-11+4d$, by total mass 33. This is exactly the
  ten-cell argument at fifteen: its affine-code and polar-rank
  bounds depend only on the ten signed cells, and $v=1$
  gives the same contradiction.

## Ten exterior doubletons with no exterior singletons

Let $D\subset\mathbb F_2^6$ have ten points. For every
nonzero tangent frequency, $|W_D|\le4$, and when
$q(y)=1$ the bound is two. In the digit-zero paired
palette, with $T=2 W_D$, a single one is forced precisely
when $|W_D|=2$. Since ten is even, $|W_D|=2$ occurs exactly
when the cut has even cardinality, among nonzero
frequencies with the magnitude bound. Put
$\ell(y)=y\cdot\bigoplus D$, so these are $\ell=0$.
On all 64 frequencies, the number with $q=0,\ell=0$
is $(72+W(\ell)+W(q+\ell))/4$. A linear character has
Walsh coefficient 0 or 64, and a nondegenerate quadratic
with a linear shift has coefficient $\pm8$, so this number
is at least 16. Removing zero leaves at least fifteen
forced ones, contradicting $v=1$.

This excludes the final thirteen-singleton case. Restricted
polar rank four and minimum span eight are not excluded by
this result.

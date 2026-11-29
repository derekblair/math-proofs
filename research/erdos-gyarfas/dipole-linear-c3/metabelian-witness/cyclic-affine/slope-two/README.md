# A two-resonance reduction for slope k=2

Let the integer levels carry the three matchings with left-to-right step
sizes 0,1,2, and fiber maps I,I,P_e, where P_e(b)=Tb+f_e for the third
matching. T is an automorphism of an arbitrary abelian group M. Require
these levels to be distinguished in each literal witness (a cyclic period
greater than six suffices). Put D_e=f_e−f_{e+1}. The standard-library
check `python verify_k2.py` reconstructs all profiles by closed-form
signed suffix exponents; no search is needed to verify the ingredient.

The far 32-tape and near 32-tape both always close: their integer level,
shore and exponent return, and the literal formal translation is zero.
For the far tape the only same-shore, same-level prefix collision
obligations are, after a common level translate and arbitrary invertible
T powers and signs, D_e, D_{e+4}, T²D_e±D_{e+4}. There are no
different-exponent comparisons at those same-shore, same-level pairs.
Thus if these four expressions are nonzero, this tape is a simple C32
for every start b.

The near tape's equal-exponent tests are D_e, D_{e+2}, D_e±D_{e+2}.
The only other collisions are eight formal affine equations with
exponent gap one after identifying duplicate normalized right-hand
sides. They all have the same kernel ker(T−I). Therefore, if the image
(T−I)M has more than eight elements, one can choose a start b avoiding
all eight, with no finiteness assumption on M. Under no dyadic cycle
of length at most 32, the near test then forces either an endpoint zero
or D_{e+2}=±D_e, at every e. Combining e and e+2 with the far test,
whenever D_e,D_{e+2},D_{e+4} are nonzero, T²D_e=±D_e. In a nonzero
difference strip the relative lamp module is thus fixed by T⁴ even
though T may be arbitrary on other fibers.

Additionally f_a=f_{a+3}=f_{a+4} is itself sufficient for a dyadic
cycle at most 16. The abelian 16-tape uses these three third-match
source levels after shifting its origin, so all its y steps are powers
of the same affine map P. It closes in all fibers and has 16 distinct
(shore,level,integer P-exponent) triples. Its same-shore level span is
five. The exponent gap at a same-shore, same-level pair is always one
(even though the global exponent span is two). If the tape fails to be
simple at b, then P(b)=b. The separate projected simple base square
2101 has return P at the relevant source level, giving a simple C4 from
this fixed point. The four base positions are distinct.

These are only reductions and sufficient conditions. Neither the loci
with zero D_e nor the residual sign/resonance profiles are asserted
to have been exhausted. The near test does not apply to small images.

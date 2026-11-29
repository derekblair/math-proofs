# Full finite slope-minus-two affine strips

In the two-shore affine strip with level steps 0,1,−2 and corresponding
fiber transports I,I,b ↦ T b+v_e, let M be a finite abelian group, T an
automorphism, and the v_e arbitrary. A simple power-of-two cycle exists
of length at most 32|M₂|, where M₂ is the 2-primary subgroup. For odd M
there is a simple C8, C16 or C32. The same theorem holds on marked cyclic
levels of period N>9 with affine wrap, and under the usual swap and reversal
for slope 3.

For odd M, put a_i=|(T^i-I)M|. If a2=1 then T²=I and the
[full odd involution certificate](../odd-full-involution/README.md)
applies, including T=I. This uses 38,279 exact saturated chart nodes.
If a2≥3 and a1≥9, the [large-image chart](../slope-minus-two/README.md)
works: 8/a1<1 and 3/a1+1/a2<1. In the remaining subcases a1 is 3,5 or 7
and a2=a1. The [small-image proof](SMALL-IMAGE.md) supplies exact
closure for all these cases. It checks every relevant mixed subset,
an integral projection for the surviving size-five/size-seven types
and an exact 27-assignment repair of the ternary obstruction (12
eligible assignments). All words from the small-image proof stay within
same-shore span 9; the ternary repairs are literal C16 tapes in three
offset levels. All steps are distinct modulo N>9.

Projecting general M to M/M₂ makes the fiber odd. Lift the resulting
simple power-of-two cycle via the [affine dyadic orbit
lemma](../full-slope-two/README.md). Its return map on a fiber above one
quotient vertex is affine, has an orbit of dyadic length at most |M₂|,
and lifts the simple cycle to one of the claimed length. The Lean lemma
in the slope-two packet checks the affine orbit and lifted-vertex
injectivity, not this full graph theorem.

The small-image chart reuses the earlier chart bytes without duplication.
Run `sh replay.sh` here (Python 3, SymPy 1.14). The resulting full finite
slope case still does not resolve other quotient geometries or the
general Erdős–Gyárfás conjecture; the chart arguments are not
end-to-end Lean proofs.

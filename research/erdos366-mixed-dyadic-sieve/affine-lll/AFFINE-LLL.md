# Extracting a translated strip equation with ordinary exact LLL

The [adaptive norm theorem](../higher-order/UNIFORM-HIGHER-ORDER.md)
uses a rational affine box to find a hyperplane containing all integer
lifts of a thin curve segment. A general fixed-dimensional integer
programming call is unnecessary. This specializes the existing
[short-normal approach for mixed searches](../../erdos-366-mixed-dyadic-sieve/MIXED-LLL-REPLAY.md)
to the uniform norm rows. An exact rational LLL call, followed
by rational dot products, finds that hyperplane or certifies that the
box is empty. This preserves the bit exponent \(136/619+o(1)\), since
the dimension is fixed and only a constant shrink in strip widths
(or block length) is needed. It does not improve the exponent itself.

Let the translated body be
\[
  \|Mz-b\|_\infty\le1,\qquad z\in\mathbb Z^n,
\]
where \(M\) is an invertible rational matrix. Take an LLL-reduced
basis \(v_1,\ldots,v_n\) of \(M\mathbb Z^n\) at parameter \(3/4\).
One can clear denominators for exact integer LLL and divide the
reduced basis by the common scale afterwards. Let \(v_n^*\ne0\)
be the orthogonal last Gram–Schmidt vector and put
\(\ell(y)=\langle y,v_n^*\rangle/\|v_n^*\|_2^2\). On the lattice,
\(\ell(Mz)\) is its last reduced-basis coordinate and is integral.
On the translated box its distance from \(\ell(b)\) is at most
\[
 \rho = \|v_n^*\|_1/\|v_n^*\|_2^2\le \sqrt n/\|v_n^*\|_2.
\]
Size reduction plus the Lovász inequalities give
\(\|v_i^*\|\le 2^{(n-i)/2}\|v_n^*\|\). Hence if
\[
 |\det M|>2^{n(n-1)/4}(2\sqrt n)^n,
\]
then \(2\rho<1\). Intersect
\([\ell(b)-\rho,\ell(b)+\rho]\) with the integers exactly by ceil
and floor. If empty there are no true lifts; if nonempty it is a
single integer \(k\). In the latter case the exact hyperplane is
\((\ell M)z=k\), with nonzero integral normal. It can contain
spurious integer points, and need not itself prove there is a solution.
The norm assertion is used only in the proof; the implementation
checks \(2\rho<1\) using rational arithmetic.

For a lifted higher-order block, \(M\) is the residual affine
transformation followed by the reciprocal half-widths. The small-volume
condition in the adaptive proof can be tightened by an arbitrary fixed
factor less than one, by reducing its fixed block-width multiplier.
The factor \(2^{n(n-1)/4}(2\sqrt n)^n\) is fixed and such a shrink pays
for it. Blocks that shrink below one integer step are covered by the
same direct-scan fallback and row count. Substituting the extracted
hyperplane into the original norm equation gives the same nonzero
fixed-degree polynomial; exact root recovery and original verification
are unchanged.

## Replay

Run `python replay.py` with Python 3 and SymPy. The integer LLL control
checks the proposed SymPy basis over standard-library fractions,
asserting size reduction and the Lovász inequalities. A pure Fraction
LLL fallback handles an inconsistent backend assertion. The sample implementation uses exact interval
arithmetic and rational polynomial root recovery. The row controls
compare against scanning every integer in each small test block.
The fixed-residue whole-row helper chooses dyadic blocks by exact
determinant comparisons and is also tested against literal search. The
complex disk bound used in those controls is deliberately loose: on
a shell \(|w|\le(5/4)U\) and \(|w-\alpha|\le(13/4)V\), so for
\(e\le5\) the factored radicand is at most
\((13/4)e(5/4)^{e-1}VU^{e-1}\) in magnitude. Thus its square root is
bounded by \(64P\), and a geometric Taylor-tail factor of two covers
\(h\le V/8\). The code separately pays for every Taylor coefficient
error from the rational square root at the block origin.

This checks the exact translated-strip solver, not a fully integrated
outer dispatcher, CRT factorization or its large-input performance. It is not a Lean proof.

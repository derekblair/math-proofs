# Sharp one-atom excess for Agrawal's one-sided binomial KL moment

For a binomial count $K\sim\operatorname{Binomial}(n,p)$, write $M_+(x)$
for the one-sided moment in [Agrawal, Conjecture IV.2](https://arxiv.org/pdf/1904.02291#page=9)
at $x=t/n$. The strict upper tail $K>np$ is tilted; the other
outcomes contribute their original mass.

**Lean result.** If $n-1\le np<n$, the strict tail is the final count.
For every $0\le x<1$ in this regime,

$$
M_+(x)-1 \le \frac{2}{e}\left((1-x)^{-1/2}-1\right).
$$

The coefficient $2/e$ cannot be decreased even for $n=1,p=e^{-1}$.
It is thus a necessary coefficient for a uniform bound of this form.
The proof establishes the scalar inequality for $z^{1-x}-z$ and
uses $z=p^n$ for the strict-tail atom. Its sharpness proof uses
explicit real inequalities, without assuming a numerical optimum.

The standalone `AgrawalIV2AtomReplay.lean` checks
`agrawal_IV2_upper_single_atom_sharp` and
`one_atom_excess_coefficient_ge`.
The separate `AgrawalIV2ReflectionReplay.lean` checks that at $p=1/2$
the two one-sided moments equal $(1+M(x))/2$, where $M$ is the
two-sided moment. This is an exact reduction from IV.1 at $p=1/2$.

Use Lean 4.34.1 and mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612` to replay each file separately.
Both were checked with only the standard axioms; `SHA256` records the
exact inputs. The fixtures reproduce the relevant literal binomial
moment definitions from the pinned angular and binomial developments.

## Open question

Does $2/e$ bound the excess coefficient for **all** binomials?
A floating-point scan of 1,787,240 ratios found no counterexample.
Its largest ratio was 0.73575888063, seen on the reflected side at
$n=16384,np=1,x=2^{-27}$. The scan discards terms with $aD>45$;
it is not a proof or a rigorous enclosure.

    g++ -O3 -std=c++20 -fopenmp iv2-scan.cpp -o /tmp/iv2-scan
    OMP_NUM_THREADS=4 /tmp/iv2-scan

Neither the uniform $2/e$ bound nor the original full IV.2 is
proved by this draft. No priority claim.

# Las Vegas recovery with overlapping holder sets

This is a decoder for the ideal authenticated opaque symbol channel
in the [domain-distance result](../active-quorum/PROOF.md). It is
not a new KEM, an ML-KEM strength claim, a deployed protocol, or
a way to recover a key from an unauthenticated source. The inputs
are synthetic authenticated domain records with the same trust,
exposure, and failure assumptions as the preceding result.

Let \(m\) distinct publicly specified points encode a degree-below-\(t\)
polynomial over a finite field. Each domain holds a specified set of
point values. Let \(d=m-t+1\), and let \(D\) be the minimum size of
a union of holders of \(d\) points. The earlier result establishes
uniqueness precisely when \(2f+a<D\), where \(f\) and \(a\) cap faulty
and absent domains. We allow arbitrary overlap, without disjointness
or a group-wise majority assumption.

## Recovery with an exact, minimax sampling rate

Fix a genuine responding transcript. Let \(a_0\le a\) be the
observed number of absences, \(N\) the number of responding domains,
and \(f_0\le f\) the actual number of faulty responders. Supply any
certified integer lower bound \(\Delta\le D-a_0\), with \(\Delta>2f\).
The conservative choice \(D-a_0\) is permitted when \(D\) is known.
An independently bounded punctured minimum holder-union may be
larger and improve the sampling rate; it also suffices in place of
this conservative bound.

In each trial omit a uniformly random set of \(r=\Delta-1\) of the
\(N\) responders. The rest cover at least \(t\) positions: otherwise
the omitted and absent domains would contain the full holder union
of \(d\) missing positions, contradicting the certified lower
bound. Choose any \(t\) distinct positions with any one retained
report per position, and interpolate a candidate polynomial.
Validate it against *every live domain vector*, counting a domain
once when any one of its held symbols disagrees. Return only if
that count is at most \(f\), the observed absence count is allowed,
and the enrollment and transcript constraints have passed.

When the omitted set contains all \(f_0\) faulty domains, the
candidate is the genuine polynomial and passes. Thus each
independent trial succeeds with probability at least
\[
           p_0 = \frac{\binom{r}{f_0}}{\binom{N}{f_0}}
                  \ \ge\ \frac{\binom{r}{f}}{\binom{N}{f}} .
\]
The second inequality follows by comparing successive ratios
\((r-f_0)/(N-f_0)\le1\). Validation plus distance certifies the
output even on a trial retaining faulty domains. Each trial uses
polynomial-many field operations (interpolate on \(t\) points,
evaluate at the \(m\) registered points, and scan the reports).
Therefore the expected trial count is at most
\(\binom{N}{f}/\binom{r}{f}\), including when overlaps make the
disjoint-GMD decoder inapplicable. Under the valid-transcript
promise this is Las Vegas: there are no erroneous outputs and
termination occurs with probability one. In an implementation
needing a finite runtime on off-promise input, a retry cap should
return failure without ever bypassing validation. On valid input
the cap's failure probability is at most \((1-p)^M\) after \(M\)
trials, using the conservative probability \(p\) above.

The uniform choice is minimax **for transcript-independent
omission trials of at most \(r\) domains**, under the criterion of
including every fault. For any sampling distribution on such sets,
average its success over all \(\binom N f\) possible \(f\)-sets.
Each sample includes at most \(\binom r f\) such sets, so some
fault set has success probability at most the displayed ratio.
Uniform \(r\)-sets attain that ratio for every fault set. This is
not a lower bound for decoders using transcript evidence, nor does
it say validation cannot accept a genuinely correct candidate that
retained a faulty domain.

At a fixed redundancy ratio with \(r\ge\alpha N\) and
\(f\le r/2\), expected trials are bounded by \((2/\alpha)^f\).
The sampling rule counts operational faults after authenticating
identities. It neither changes the earlier confidentiality game
nor supplies missing real-world authentication, compromise
isolation, or API protections.

## Replay

The standard-library replay uses small finite fields and literal
fault/absence sets. It verifies the union distances, exact
hypergeometric counts, interpolation/validation, and independent
exhaustive polynomials on randomly constructed overlapping
holder systems. It exercises both successful omitted sets and
malicious retained reports. It is not production code, a
cryptographic benchmark, or an attack against a service.

This is an information-set decoder in the sense of
[Prange's classical method](https://doi.org/10.1109/TIT.1962.1057777);
the contribution here is its exact adaptation to overlapping
domain-wise polynomials, using the punctured holder-union
certificate. No claim of a novel general coding method or a
stronger encryption primitive is made.

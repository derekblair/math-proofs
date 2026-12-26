# A sharp protected-state entropy floor under full post-retirement snapshots

This is an information-theoretic comparison for the fixed, independently
enrolled key envelope. It is not a new encryption primitive, a computational
attack, a claim about ML-KEM, or a security claim about an implementation.

## Common setup and witness cuts

Let X=(X_1,...,X_m) be the same genesis object-key vector throughout, each
coordinate taking values in a d=2^b element alphabet, b≥1. Let P be the
public genesis transcript, S_0 the protected genesis state. All X are jointly
recoverable from (P,S_0), with no additional secret or charged online opener.

For each i assume there is a permitted post-retirement trajectory and a
cut with view V_i, including the full snapshot and the public transcript
through the cut. Its public prefix includes P. From V_i all keys other
than i are jointly recoverable with zero error; previous disclosures or
archives of X_i are not part of the promised security. Assume the joint
statistical distance between (X_i,V_i) and an independent uniform key
paired with V_i is at most δ_i. The cuts are evaluated as random views of
the same enrollment distribution and common X,P; they need not occur on
one trajectory or be given jointly to an adversary. No private helper can
be excluded from the state accounting while still enabling the stipulated
zero-error opens.

## Exact and statistical entropy bounds

For a distribution p on d outcomes, write u for uniform and
t=TV(p,u)=Σ_{p_x>1/d}(p_x−1/d). The relative entropy is
Σ_x p_x log₂(dp_x), with zero term at p_x=0. Discarding its negative terms
and using convexity of x log₂(dx) on [1/d,1] puts each positive term below
the chord joining (1/d,0) to (1,b). Thus

    H(p) ≥ b(1−t/(1−1/d)).

By data processing the statistical assumption is unchanged or improved
when V_i is mapped to (P,X_{−i}) by the exact recoverability assumption.
The resulting total variation distance is the average of the conditional
TV distances of X_i given (P,X_{−i}) from uniform. Applying the linear
bound inside that average gives

    H(X_i | P,X_{−i}) ≥ b(1−δ_i/(1−2^−b)).

Assume 0≤δ_i≤1−2^−b; a larger bound may be capped there. The chain rule
and monotonicity of Shannon entropy under conditioning give

    H(X | P) = Σ_i H(X_i | P,X_1,...,X_{i−1})
             ≥ Σ_i H(X_i | P,X_{−i})
             ≥ Σ_i b(1−δ_i/(1−2^−b)).

Since X is recovered without error at genesis, H(S_0 | P)≥H(X | P).
For a common δ the bound is mb(1−δ/(1−2^−b)). If keys have different
alphabet sizes 2^b_i, apply the same coordinate argument. A fixed c-bit
protected state has conditional entropy at most c. The argument imposes
no bound on the length or time evolution of the public transcript; that
transcript can include public randomness and public routing.

For perfect secrecy the bound is sharp: store independent uniform words
in the protected state and erase the designated word, leaving independent
other words readable. Statistical tightness is at the conditional-entropy
level: publish a public flag and an independent uniform X_i exactly when
the flag for i is on, and keep unflagged keys protected. The witness cut
erases the designated key if retained. A flag of marginal probability
p_i gives δ_i=p_i(1−2^−b) and protected entropy Σ_i b(1−p_i). This example
explicitly spends the distinguishing allowance on publicly revealing a
key; it is not a deployment recommendation. For common δ on the grid
p=L/m, 0≤L≤m, select a uniformly random L-subset for the public flags. The
initial protected encoding has exactly (m−L)b bits for every flag set,
so the corresponding fixed-width storage bound is also attainable on
this grid. Independent flags only establish tight entropy, not a claim
about worst-case stored bits for arbitrary off-grid δ.

## What the bound says in the existing 512-object fixture

The [bounded selective snapshots note](../pq-bounded-selective-cuts/PROOF.md)
uses 512 distinct size-six supports on 12 coordinates, namely the largest
512 numerical bit masks with six set bits. At the first cut retiring only
object i, exactly its support is absent from the first bank; all other
banks are unchanged. Since no other equal-size support is contained in it,
every other object still has a live supporting coordinate in every bank.
Thus the authorized live-object predicate has the singleton private-witness
shape for every i. Hypothesize a full-state view that reads all those other
keys and makes the designated key uniformly independent of the view.
Then b=256 and m=512 force 131,072 protected bits = 16,384 bytes at genesis
for perfect secrecy, even with unlimited public routing. The 160-byte
figure in that predecessor is a packed *seed* budget in a computational,
selectively exposed model. The theorem says the two guarantees cannot be
interchanged; it does not refute the existing construction on its terms.
It also does not cover views that cannot jointly read the other keys,
states with previously released challenge keys, or systems relying on
uncharged inaccessible external secret material.

[Puncturable key wrapping](https://eprint.iacr.org/2022/1209) and
[puncturable encryption](https://www.ieee-security.org/TC/SP2015/papers-archived/6949a305.pdf)
provide computational deletion mechanisms with different security games.
[NIST ML-KEM](https://csrc.nist.gov/pubs/fips/203/final) remains unchanged.
No global literature priority, Lean verification, or production
validation is claimed.

Replay with python3 -I verify.py. The small entropy controls use only
integers, not floating-point logarithms.

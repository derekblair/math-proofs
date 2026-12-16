# Ordinary girth at most 78 for cubic Haar graphs of class at most eleven

`HaarClassEleven.any_ports` proves in Lean: if the eleventh zero-indexed
lower-central term of a group is trivial, any three distinct ports give
an original-port simple even cycle of length between 4 and 78. No
finiteness or group-order restriction. Not a sharpness or dyadic claim.

Normalize the ports to 1,a,b and encode them 0,1,2. A port word evaluates
with exponents alternating +,- starting on the left layer. Put
```
P = 01201201012012102101021010
Q = 0101201210210102102012
W = 201201012012102102102101021020120101201012012102101021021021020120101201210210
```
Let H=[b,a^-1], C=[a,b], R=[b,a]. The value of Q is a conjugate of
[C,[R,a]^-1], so lies in gamma_5. The value of P is H^-1 Q H
and also lies in gamma_5. The value of D=P^-1 Q is [H^-1,Q^-1],
hence lies in gamma_7 since H is in gamma_2. The literal W is
a conjugate of [P,D], which lies in gamma_12 and so closes in class 11.
Lean independently normalizes the group identities, proves each
lower-central membership and extracts a cycle from the concrete
closed nonbacktracking port walk. The extraction and bracket tools
are adapted from the earlier class-eight and class-nine certificates.

The search paired gamma_5 words with identical degree-five Magnus
terms. For the best hit, the explicit depth-two conjugator shows the
stronger degree-twelve certificate; the Lean theorem does not depend
on Magnus or the search. A separate exact Python integer expansion
checks W has zero coefficients through degree 11 and 192 nonzero
degree-12 terms; this literal relation does not extend to arbitrary
class 12.

## Replay

- `bash verify.sh /path/to/built/mathlib4`: build four modules in clean
  temp output with Lean 4.34.1, Mathlib
  d13f23b723b8a846827a245b89c10fc7d3f11612, `--trust=0 -DwarningAsError=true`.
  Local exit 0, six printed audits all propext, Classical.choice and
  Quot.sound. Independent replay of this pin is pending.
- `python3 replay11.py`: independent exact word and degree checks.
- `g++ -O3 -std=c++17 search10.cpp -o search10 && ./search10 26`:
  3,354 depth-four candidates, including 264 depth-five candidates;
  best exhibited word 78. This does not rule out shorter words or
  smaller girth bounds by other methods.

## Context

This is separate from the independently replayed class-nine draft #330
at 68195ddd. For comparison the [Exoo–Jajcay nilpotent-voltage bound](https://www.sciencedirect.com/science/article/pii/S0195669810001757)
on the three-edge dipole specializes to 288 at class 11. The
[Elkasapy–Thom](https://arxiv.org/abs/1311.0138) and
[Elkasapy](https://arxiv.org/abs/1610.09725) papers concern different
unweighted word metrics and efficient lower-central constructions.
Targeted search dated December 8, 2026 UTC found no matching
class-eleven port bound in the sources inspected; priority is not
established. No sharp bound, dyadic theorem, or full Erdős–Gyárfás claim.

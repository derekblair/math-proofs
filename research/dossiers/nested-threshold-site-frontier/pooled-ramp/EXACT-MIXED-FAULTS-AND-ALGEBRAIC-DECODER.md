# Exact logical-slot frontier for mixed faults and a commitment-free decoder

In the four-domain, 130-site identity-aware model, keep perfect privacy against an entire domain and 63 sites. The dealer is honest. The decoder knows which domain is unavailable (if any), missing/erased physical sites are identifiable, and all replies are correctly labelled by their public positions. At b other physical sites, every supplied symbol may be arbitrary. This is zero-error recovery against worst-case forged replies, without per-slot consistency commitments or a secret decoder aid. It does not model compromise of honest keys, active confidentiality of a ciphertext envelope, or malicious dealers.

Let (e_1,b_1) be the mixed budget with one whole domain unavailable and (e_0,b_0) the budget with all four online. Set f=e_1+2b_1 and g=e_0+2b_0. Then the **exact minimum number of logical slots** for arbitrary zero-error sharing and decoding is
```
max(A(f),4g−4), for f≤41 and g≤64;
A(0)=130, A(1)=131, A(f)=127+3f for f≥2.
```
Outside this range it is impossible. The construction takes polynomially many field operations and at most six field symbols per slot. At 247 slots it can correct 20 malicious physical sites with one domain down or 31 with all up, without weakening the privacy promise. At 252 slots the respective maxima are 20 and 32. With 151 slots the lighter two-symbol construction below corrects 4 malicious physical sites with one domain down and 14 with all up, both with polynomial-time decoding, no extra per-slot bytes, and the same original privacy. There is no comparison to an unauthorized real system.

## Exact lower and upper bound

Any code and decoder that correct up to b arbitrarily modified sites and e known erasures must also determine its secret after any e+2b known site erasures. Otherwise take two legal source transcripts with different secrets agreeing on the observed positions. Partition their erased positions into E,B_1,B_2 with sizes at most e,b,b. Feed the decoder E as missing and common replies elsewhere except that the B_1 symbols come from the first transcript and B_2 symbols from the second. The resulting observation could be the first transcript with at most b alterations, or the second with at most b alterations. The same contradiction holds after the designated full-domain outage. The argument is for zero error, with common public decoding data and no separate secret authentication oracle. It allows arbitrary schemes, not just linear ones. The [joint identity-aware erasure frontier](JOINT-IDENTITY-AWARE-FRONTIER.md) now gives the lower bound.

For sufficiency take the attaining topology and the earlier triangle-plus-triple polynomial construction. Every edge or triple gate used for recovery has n'≥64+e+2b distinct physical indices, for the applicable e,b. Apply ordinary [Berlekamp–Welch decoding](https://people.csail.mit.edu/madhu/papers/1992/gemmell.pdf) to its scalar Reed–Solomon word after removing known erasures. For copies at the same site take a fixed first available record for that gate; either all copies at the site are correct or the site is already within the fault budget. This makes at most b erroneous evaluations in each gate. Recover the required pads and combine as in the original scheme. The shares and privacy distributions are unchanged, and scalar decoding is polynomial in the number of physical indices. In the match of separate site budgets for all-online and one-down faults, no per-slot authentication commitments are needed; a system may independently need integrity and authentication for other reasons.

Example, both erasure counts zero: A(40)=247 and 4×62−4=244, giving 247 slots at (b_1,b_0)=(20,31). For (20,32) the second bound is 252 and controls. A full-domain fault does not spend any of the physical fault union, as in the base model. Insufficient reply availability outside the guaranteed budgets is not assumed to produce a detectable failure in every case; within budget decoding always returns the correct secret.

## A lighter common-locator decoder

The two-evaluation coupled code stores observables M_i V(x) at each slot of type i for a true polynomial vector V=(P,A,B), with coordinate degrees <h=64. The public matrix M_i has two rows and its kernel is the singleton line of type i. For e known erased sites and at most b corrupted sites, solve simultaneously for a monic polynomial E of degree b and three numerator polynomials U of degree <h+b:
```
M_i U(x) = E(x) y_(i,x)
```
for each available labelled observation y. Coefficients of U and the lower b coefficients of E are the linear unknowns. True E can vanish at all corrupted sites; if there are fewer than b, multiply by any monic filler to reach degree b. Then U=E V solves all equations including arbitrary errors. For any solution, U−E V vanishes on **all uncorrupted constraints**, in the sense that the corresponding M_i evaluate to zero there. Its coordinate degrees are <h+b. If the uncorrupted geometry uniquely determines such a tuple, necessarily U=E V for every solution, so exact division recovers V. This is a common error-locator extension of the standard scalar method, not a claim of novelty for scalar decoding.

Thus the [generic rank criterion](EXACT-GENERIC-INTERPOLATION-CRITERION.md) at threshold h+b supplies the following sufficient efficient all-online decoding test, where D counts initial multislot sites, B is the largest initial singleton count, and N is total sites:
```
e+b ≤ N−(h+b)−B,
2(N−e−b)+max(0,D−e−b) ≥ 3(h+b).
```
One prechosen generic label set can satisfy the finitely many applicable degree/mask determinants simultaneously; this is not an explicit certified set. A conservative dense Gaussian elimination uses polynomial field time (for fixed four domains and h+b≤N, O(N^3) operations and O(N^2) space). No speed benchmark is claimed. If one whole domain is down, use the simpler three scalar pair decoders under e+2b≤f; there is no common-locator slack loss in that mode.

For the 151-slot layout, N=130,D=21,B=28. All up at b=14,e=0 the second test is 2×116+7=239≥234 and the first holds. At b=15 this sufficient method's second test fails (236<237), which does **not** prove decoding impossibility. The erasure distance of the same two-symbol code in fact guarantees information-theoretic recovery up to b=17 with e=0; brute force can guess the faulty sites and check each candidate against the observed word, while polynomial-time recovery at that full radius is left open. Both modes of the 151-slot decoder retain the matched 176,368 raw slot bytes of the two-symbol code, excluding headers and signatures.

Six hundred exact differential fixtures over GF(257) used a small three-coordinate version with four line types, one erased site and one arbitrarily corrupted site, checking full-rank nullspace and solution division. These validate the decoder algebra under the stated interpolation condition, not computational cryptographic security, runtime on the 130-site system, independent review, or Lean.

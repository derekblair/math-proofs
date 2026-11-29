# Generic frontier in the low-outage four-domain model

Let C=c+1 be at least 12, where c physical-site
disclosures are allowed, and let f be the number of additional
physical-site outages, with 0≤2f≤C. As in FRONTIER.md, the
outer threshold is three of four; one additional independent
domain may be disclosed or unavailable. This is nested
independent local threshold sharing, not arbitrary encodings.

Put B=6C+12f and H₂=3C+4f. For physical site cap U:
- U<C+f is infeasible.
- C+f≤U<C+2f has optimum 3C+1+4f.
- U≥C+2f has optimum min(H₂,M₀), where
  M₀=max(2C+(C mod 2)+4f,ceil((B−U)/2),B−3U).

## Lower bound

Repeat the overlap argument of FRONTIER.md with the new
parameters. Zero high domains means U≥C+2f and yields
M≥2C+(C mod 2)+4f, 2M+U≥B, and M+3U≥B.
For odd C the parity increment follows because a sum of exactly
2C would force all six pair sums to equal C, impossible
for four integer thresholds. The thresholds of the
three low domains in the one-high case sum to at least
3C/2 and their overlap count is at most twice that sum
minus 3C. This gives U≥C+2f, M≥5C/2+4f, and
M+U≥4C+7f. If M<H₂, then U>C+3f, so M+3U≥B.
For U≤2C+2f the latter sum bound also implies 2M+U≥B;
for U>2C+2f use M≥5C/2+4f and 2f≤C. Thus one high
cannot beat both H₂ and M₀. Two high domains require a
low-pair union of size ≥C+2f, and M≥H₂. Three or four
high domains require U≥C+f, and their respective capsule
floors are 3C+1+4f and 4C+4f. The parameterized arithmetic
lower envelope is Lean-checked in AllParityEnvelope.lean.

## Constructions

For cap C+f, put three high domains of threshold C on all
C+f sites, and the remaining one (threshold one) on f+1.
For cap C+2f, arrange two disjoint low rosters at thresholds floor(C/2)
and ceil(C/2), each with f additional sites, and house both high domains on any C+f
of those sites. These constructions respectively attain
the three-high and two-high targets.

It suffices to construct the all-low case when M₀<H₂,
so K=M₀−4f<3C. All constructions use balanced thresholds
differing by at most one, hence 0<k_i<C. There are two cases.

1. If M₀=B−3U, it is at least the pair bound, so x=B−5U
   is nonnegative. Use x triple sites and y=U−C−2f
   pair-only sites per unordered pair. Split x as evenly
   as possible into a_i sites missing domain i, and set
   k_i=3C+5f−2U−a_i. Then n_i=k_i+f, and the overlap
   of i,j is x−a_i−a_j+y=k_i+k_j−C. Total sites U
   and capsule count M₀ follow by summation.

2. Otherwise the floor or the pair bound attains M₀. Initially assign
   s_ij=k_i+k_j−C pair-only sites per pair. No pair count
   is negative: for even C each k_i≥C/2; for odd C and K≥2C+1
   at most one k_i=floor(C/2), the rest are at least ceil(C/2).
   The singleton count required per domain is
   A−k_i, where A=3C+f−K. If all are nonnegative, use
   them. The physical site count is B−2M₀≤U.

   The only rounding issue is 5M₀>2B, equivalently
   K>4A. It cannot occur when the floor attains M₀, so
   the pair ceiling attains M₀. Since the triple bound holds,
   U−(B−2M₀)=1 and ℓ=5M₀−2B=K−4A is in {1,2,3}.
   (The implication is kernel-checked as boundary_mix.)
   Balanced thresholds have ℓ entries A+1 and the rest A.
   Choose one triple containing all ℓ oversized domains,
   and subtract one pair-only site for each pair inside
   it. Every such pair count is at least one because
   5K>12C+4f and C≥12 imply 2floor(K/4)≥C+1.
   The new triple preserves all pair overlaps but reduces
   per-domain occupancy by one for each included domain.
   Their required singleton counts increase by one, so all
   counts are now nonnegative. Total sites increase by
   exactly one compared with B−2M₀, and fit exactly U.

These are exact combinatorial patterns. Run python -B generic_all_parity_check.py
for 314,034 occupancy checks at C=12,...,100 over all f and
the relevant site caps. The arithmetic lower bound was checked
in pinned Lean 4.34.1 with standard axioms. Neither test is an
implementation or a claim of concrete cryptographic security.

# Exact heterogeneous multi-tier setup/helper frontier

This is a resource theorem for one frozen, ideal opaque authenticated-domain wrapper. It covers threshold recovery tiers with different admitted faults and heterogeneous provisioning, including unused sites. It neither modifies ML-KEM nor bounds communication for other computational primitives or deployed systems.

## Model and result

There are \(n\) domains with independently shared private pad blocks \(X_i\), of fixed alphabet capacities \(c_i\) bits, ordered \(0\le c_1\le\cdots\le c_n\). There is no other shared decoding state and no public discussion after the single authenticated wrapper header \(W\) except already-modelled measured captures and approved output releases. Setup, authentic labels, typed exact grants, irreversible history and the hidden decoder/sink are the same independent premises as in the prior tiered-helper packet. Corrections or faults visible to the adversary are not a new secret-dependent feedback oracle. The target tuple \(S=(S_1,\dots,S_m)\) has independent uniform components of fixed positive lengths \(\ell_j=\log_2|\mathcal S_j|\) and is exactly jointly uniform given \(W\) and any h captured blocks; captures exposing persistent state count cumulatively by physical domain. Within tiers a total \(\ell_{\rm p}\) bits of keys may be independently prescribed before the wrapper, jointly uniform and independent of the entire native pad setup. Generated outputs need not be independent of setup.

Tier j is recoverable from any \(t_j>h\) genuine originals and the header. For an active tier tolerate \(b_j\) wrong payloads and \(a_j\) absences with \(t_j=n-2b_j-a_j\) as the effective threshold, by the preceding ambiguity converse and Reed–Solomon attainment. Different tiers' legal budgets are separate; no claim is made if an execution violates them or the permitted read profile. Put \(N=n-h,\ r_j=t_j-h,\ d_j=N-r_j=n-t_j\).

Define an LP with variables \(a_{ij}\ge0\) for \(1\le i\le N\), and \(L_j\ge0\), by
\[
 \begin{split}
 0\le a_{1j}\le\cdots\le a_{Nj}\le L_j,\qquad
 &\sum_j a_{ij}\le c_i\quad (i\le N),\\
 &\sum_{i=1}^{r_j}a_{ij}\ge \ell_j\quad(\text{each } j).
 \end{split}
\]
Let \(B_*\) be the minimum of \(\sum_j d_j L_j\). If the LP is infeasible no wrapper can meet exact correctness and secrecy. Otherwise for an h-set F of the **largest** capacity sites (ties fixed publicly), every possible \(x_F,w\) satisfies
\[
 -\log_2\Pr[W=w\mid X_F=x_F]\ \ge\ B_*+\ell_{\rm p}.
\]
This is a one-shot pointwise conditional min-entropy lower bound, hence a fixed-header-length obstruction, for any nonlinear or randomized wrapper in the ideal model. Independent per-tier sparse field layers attain the Pareto point (both setup and helper) whenever a minimizing allocation/depth is field-aligned, and exactly in rate after rational subpacketization. An unaligned fixed-size packet can require extra field-word space. Thus joint cross-tier coding cannot beat this heterogeneous helper/setup LP in its stated resource model; different tiers may still use different pad *slices*, at different physical sites, and pad slices from different tiers may share one native capsule.

## One-shot posterior allocation via the finite subset entropy inequality

Fix \(F,x_F,w\) of positive probability and regard the rest under that posterior. The N remaining pads have entropies \(H_i=H(X_i)\le c_i\); the source tiers stay jointly uniform and independent. For each tier every \(r_j\)-subset of the remaining pads determines \(S_j\) because the captured h coordinates and header, fixed now, complete a qualifying \(t_j\)-set. Define \(\nu=H(X_1,\dots,X_N\mid S)\) under this posterior.

We use the established finite weighted subset entropy inequality of [Yeung–Zhang](https://doi.org/10.1109/18.749006) in the form of [Jiang–Marukala–Liu, Theorem 2 and the retained terminal term of Eq. (41)](https://arxiv.org/pdf/1111.0689). For every nonnegative weight vector \(\lambda\), define \(f_r(\lambda)\) as the maximum total weights on r-subsets with each coordinate's incident weight at most \(\lambda_i\). The cited theorem gives simultaneously optimal packing weights at every size r for which the corresponding weighted subset entropies weakly decrease between consecutive sizes, for any joint law. Therefore the same weights work conditional on any earlier revealed tiers, by averaging over those values. Bundle tiers having the same \(r_j\) and treat unoccupied subset sizes as entropy-zero tiers. Iterate the inequality from size one through N, inserting the exact chain rule at size \(r_j\) (every such subset already decodes that tier), to obtain the finite inequality
\[
 \sum_i\lambda_i H_i
 \ \ge\ \sum_j f_{r_j}(\lambda)\ell_j+f_N(\lambda)\nu,
 \qquad f_N(\lambda)=\min_i\lambda_i.
\]
No limit, invented coding resource, or approximate decoding is needed for this inequality. Here the usually discarded \(N\)-subset conditional-entropy term is essential.

For completeness, let \(P_{r,\ell}\) consist of nonnegative allocation vectors whose every r-subset sums to at least \(\ell\). Its minimum linear cost at weight \(\lambda\ge0\) is \(\ell f_r(\lambda)\) by ordinary LP duality. These are upward-closed polyhedra, so all nonnegative support inequalities characterize their Minkowski sum (a separating weight with a negative component has no finite lower bound on an upward ray). Applying the displayed inequality shows that the actual entropy vector H admits allocations \(u_{ij}\) for every tier and an extra vector for a full-N demand of size \(\nu\), all fitting coordinatewise within H. The extra vector is an accounting device, not a new secret actually generated. In particular
\[
 \sum_i H_i-H(X_1,\dots,X_N)
 \ \ge\ \sum_j\left(\sum_i u_{ij}-\ell_j\right),
\]
because the extra vector has total at least \(\nu\) and \(H(X)=\nu+\sum_j\ell_j\) by exact recovery of all tiers from all N blocks. This is the posterior total correlation lower bound, now sensitive to heterogeneous capacities rather than only the average.

## Simultaneous monotone balancing and the pointwise header bound

We can rewrite the genuine tier allocation in nondecreasing order for *each* column, in the common ordering of c, **without changing its column totals**. Among all feasible allocations with those same column totals and row caps \(c_i\), take one minimizing the sum of squared entries. For any \(i<k\), write \(x_i,x_k\) for the row sums. If \(x_i>x_k\), average both rows across every tier; both row caps still hold since the mean is at most \(c_i\le c_k\). This strictly decreases the square objective and never decreases any tier's sum of r smallest entries. Otherwise \(x_i\le x_k\). If a tier column has an inversion \(u_{ij}>u_{kj}\), some other tier column has the opposite inversion; transfer a sufficiently small common amount in the two opposite directions in those two columns. Each pair is made more equal, row sums and column totals are unchanged, minimum r-set sums cannot decrease, and the square objective drops. Both contradictions establish common ordering. The minimum exists on a compact polytope. This argument also works with any given per-column upper caps.

Now use \(L_j=u_{r_j,j}\) in the monotone vector and truncate that column above \(L_j\). The r smallest entries, and therefore all recovery constraints, survive. The truncated vector is feasible for the displayed LP. Its contribution obeys
\[
 \sum_i u_{ij}-\ell_j
 \ \ge\ (N-r_j)u_{r_j,j}=d_j L_j
\]
before truncation, since the first r entries total at least \(\ell_j\) and the others are at least the \(r_j\)-th entry. Column totals were preserved through sorting, hence the posterior total correlation is at least \(B_*\). Against the pre-header product of the N independent pad blocks and the independent uniform prescribed coordinates, Bayes' rule bounds the posterior KL divergence by \(-\log_2\Pr[W=w\mid X_F=x_F]\). The divergence includes the posterior total correlation, nonnegative single-block divergences, and exactly \(\ell_{\rm p}\) for the prescribed tuple, which is deterministic from all the blocks once the header and \(x_F\) are fixed. This closes the pointwise converse.

## Attainment and exact resource accounting

Each of the h omitted larger sites can be assigned a copy **of the row allocation sizes** of site N, since \(\sum_j a_{Nj}\le c_N\) and those sites have larger caps. It gets fresh independent pads, not common values copied from other sites. All r smallest per-tier allocations are unchanged. The full-n equivalent LP can thus be used instead, with every r_j-subset sufficient, no extra encrypted shared pads, and column depth equal to its maximum allocation.

For tier j, split its separate portion of the pad at each physical domain into equal field-word depth layers, using only domains with pad capacity through that depth. Each layer with m active sites uses polynomial dimension \(m-d_j\) and privacy threshold h. A successful layer carries \(m-d_j-h=(m-(n-r_j))_+\) target words, with \(d_j\) generated helper words plus one per prescribed word. An equivalent view is that all layers through depth x have capacity \(\sum_{i\le r_j}\min(a_{ij},x)\). Use them up to the least depth needed, bounded by \(L_j\) and attaining the target exactly up to independent generated padding unused by the API. For a partly prescribed stripe, insert only the externally prescribed high coefficients and interpolate the others through the remaining anchor count, as in the preceding sparse-layer proof, so no prescribed helper charge for unused generated symbols is necessary. Recovery follows on each active subarray at the declared physical \(b_j,a_j\), since those same site bounds still hold after ignoring the fixed nonparticipating sites. Privacy across tiers remains joint because their independent pad slices and externally prescribed sources separate exactly. The prior complete measured-path argument applies to adaptive captures and releases of other approved targets, not coherent queries or hidden output/decoder side channels.

Every rational feasible allocation can be scaled to integral field-word units with a common finite denominator (and an adequate fixed field) to get exact rate. For given fixed sizes in an aligned solution no scale-up is necessary. Compared with a one-shot fixed-width format not aligned to field words, the LP is a lower bound, not an assertion about optimal fractional-bit wire serialization.

## Fixed native capsule count: reduce to two capacity classes

If a capsule supplies \(\beta\) bits of independent ideal pad at its one authenticated domain, suppose a total M capsules must be allocated. The depth LP is no worse with balanced capsule counts: \(\lfloor M/n\rfloor\) or \(\lceil M/n\rceil\) per domain. To prove this, use the equivalent full-n LP. If counts at sites i,k differ by at least 2, move one capsule of capacity \(\beta\) from k to i. First monotone-smooth the allocation, so \(a_{ij}\le a_{kj}\) for all tiers. If the old load \(x_k\) exceeds its new cap \(c_k-\beta\), transfer \(\eta=x_k-(c_k-\beta)\) allocated bits from k to i across tiers. The enlarged cap at i can accept this since \(0<\eta\le\beta\). Moreover
\[
 \eta\le(x_k-x_i)/2
\]
because \(x_k+x_i\le c_k+c_i\le2(c_k-\beta)\). One can therefore allocate the transfer across columns without overshooting each pair's midpoint. These transfers weakly increase every r-smallest sum and never increase a column maximum. Thus the old depths remain feasible. Iterate until balanced. This minimizes the LP over fixed total capsules; it does not turn unaligned allocations into arbitrary exact finite byte schedules.

Write \(M=qn+s,\ 0\le s<n\). Average within the two equal-capacity classes, preserving feasibility and depths. Call the per-tier per-domain allocations \(a_j\) for the n−s sites with q capsules and \(b_j\ge a_j\) for the s sites with q+1. If \(s>0\), put \(u_j=\min(r_j,n-s),v_j=r_j-u_j\). The exact field-aligned/rate computation is just
\[
 \min \sum_j d_j b_j+\ell_{\rm p}
 \quad\text{subject to}\quad
 \sum_j a_j\le q\beta,\quad
 \sum_j b_j\le(q+1)\beta,\quad
 u_j a_j+v_j b_j\ge\ell_j,\quad 0\le a_j\le b_j.
\]
For \(s=0\) all sites have one common per-tier allocation; set \(a_j=b_j\), capped by \(q\beta\) in total. At fixed integer capsules, this LP gives an exact obstruction and an attainment when aligned within the declared per-capsule bit slices. It takes only two quantities per tier, even with many sites.

### Examples

* **Tier-specific allocation is actually useful.** With \(n=5,h=1,t_1=2,t_2=4\), use capacities \((1,2,2,2,2)\) pad words and target lengths \(1,2\) words. Tier 1 uses one word at every site; Tier 2 uses the leftover word at four sites. Generated helper totals four words (three and one). Uniformly allocating both tiers at every site cannot work: it would need \(1+2/3>1\) words at the smallest site. The two individually minimized helper depths, even granting each tier the entire budget separately, would sum to 11/3 words and cannot be simultaneously attained. The LP shows no coupled coding improves the four words in this layout: Tier 1's \(r_1=1\) forces at least one full word per site, and the second has a zero at that smallest site and needs two more of its three smallest allocations.
* **Sharing one native pad across tiers does save capsules without mixing keys.** For \(n=24,h=3\), \(t_1=13,t_2=16\), and two 128-bit targets, one field-aligned 256-bit ideal native pad in each of 15 sites suffices: split it into a 128-bit Tier 1 region, a 32-bit Tier 2 region, and unused bits. The remaining sites carry no secret pad. The first tier alone forces at least 15 capsules by the prior single-tier count; provisioning the two tiers in distinct one-key batches would require 15+12=27. The matching minimal generated helper at 15 is \(11\cdot128+8\cdot32=1664\) bits (208 bytes). With the 1,088-byte ML-KEM-768 capsule of [FIPS 203 Table 3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf), this is 16,528 raw bytes generated or 16,560 when both keys are prescribed (32 extra helper bytes). One more capsule alone exceeds either helper, so 15 gives the exact raw optimum in this format; the two separate generated batches would consume 29,680 raw bytes (27 capsules and 304 helper bytes). This is within the opaque one-capsule-per-contributing-domain model, not an all-recipient wire comparison; it excludes keys, framing, signatures or authenticated transport. Native ML-KEM key/software/traffic assumptions and the guarded reduction remain separately assessed as before.

The field-alignment caveat is real for the layer construction: on \(n=4,h=1,t=(2,3)\) with uniform capacities two field words and one target word per tier, the generated LP optimum is \(5/2\) words. Two-copy scaling is verified with exactly five helper words. This does not claim the fractional count is an attainable one-shot field-word packet without scaling or prove a universal finite rounding rule.

## Independent exact controls

The replay uses floating-point LP search only to propose solutions or certificates; every bound is then checked with exact rational primal/dual equality, or an exact Farkas infeasibility witness. It checks 91 feasible and 181 infeasible cases comparing the reduced ordered LP with the unreduced full-subset LP; 368 two-class equalities and 968 fixed-total comparisons with deliberately unbalanced native counts; and an individually feasible but jointly infeasible profile. GF(7) verifies 80 field-aligned constructions including 42 scaled alignments, 473 privacy cases, and 958 recovery cases. Adding synthetic independent auxiliary pad coordinates to their posteriors leaves a strictly positive terminal residual \(\nu\) and separately verifies the resulting exact allocation feasibility and total-correlation bound. The small \(5/2\)-word example is replayed after scaling. Exact resource arithmetic, not live cryptographic measurements.

## Attribution and exclusions

The subset entropy/superposition step is directly inherited from [Yeung–Zhang](https://doi.org/10.1109/18.749006), [Jiang–Marukala–Liu](https://arxiv.org/abs/1111.0689) and related [Guo–Yeung](https://arxiv.org/abs/1801.02376) rate-region work. [Secure SMDC](https://arxiv.org/abs/1201.1935) and [Jiang–Liu–Miller's secure rate-region work](https://doi.org/10.1109/NETCOD.2012.6261878) already address secrecy in diversity coding. [Weak/sliding variants](https://arxiv.org/abs/2401.14723) can permit gains from joint encoding under **different secrecy**: per-tier or nonuniform constraints are not the fixed joint h-privacy used here. The contribution is the explicit public header pointwise entropy frontier for independent pads, the residual entropy accounting, the common ordered extension to captured sites, and matching one-shot/aligned sparse layer accounting under active ambiguity bounds. No generic priority claim for multilevel coding or secret sharing.

[Damgård–Larsen–Yakoubov](https://doi.org/10.4230/LIPIcs.ITC.2021.10) and [Chou](https://arxiv.org/abs/2110.10307) study public-channel secret sharing in other setup/rate models. [Alwen et al.](https://eprint.iacr.org/2022/1046) concern a different multi-recipient native cryptographic primitive; no wire superiority or replacement is claimed. [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) is the unchanged point-to-point component, if used under the separate conditional/native bridge. There is no new quantum hardness assumption, security against a compromised issuer/decoder, native ciphertext compression, Lean proof, or deployment measurement.

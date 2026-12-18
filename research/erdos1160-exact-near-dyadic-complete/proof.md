# Erdős #1160 finite bridge 46≤a≤54

For every integer 46≤a≤54, g(3·2^a)<g(2^(a+2)).

This uses the exact BNV table, Sylow-2-normalized signed generator labels and relative cohomology sequence bound of the sealed 55–79 bridge (proof SHA b9b5caf589dd5aefc5012b38bfc3812ad08a27de547f5fcd31d76f6a04c437a1). The high defect term uses the independently exact 46–239 Jordan proof d933e9995d7a672387fbc39e6815c9fced1014581e20fc9f39a51f612876db9e. No extrapolation of exact finite receipts is used.

## One fixed sharing factor of eight

After the disjoint split-marker assignment, the old marked-four population occupies one demand per target rank. The non-high values 2≤r<a/10 give at most four additional demands per rank (r=2,3,4,5); each method selected for a fixed r contributes at most one rank demand, including the joint normal and S3 branches. All unfunded and high contributions share one clean reserve demand. Thus there are at most six demands at any rank and a factor eight on each one suffices; no unrelated rank disjointness is assumed. The two sides of a marked map (normal versus quotient S3) are already summed before charging this factor.

Recompute the pinned old controller with exactly the one replacement K=(2 if d==k else 1) → K=8, no changes to core/derived-marker logic or selection. Its source hash is a7c69c51ae424c0f905a2424c70cee2efb726f655056d57782cbb3f72fa66493 at the published old uniform marked-demand source. The stated old L numbers are the fresh factor-eight replay, not the previous factor-two/one receipts. Since the exact old factor-eight packing is now used at every rank, the conservative old analytic inequality d²+11d−9b−23 is not a prerequisite on any new rank.

## Exact residual for r=2 at d=10, …, 16

The published degree-six receiver per-base marked weight for r=2 is
    (1+256(2^d−1))[(1+3·2^d+2^(2d)) E+(3+9·2^d+3·2^(2d)) T],
where b=a−4, E=Σ_{u=0}^4 Gaussian(4,u)2^(bu), T=Σ_{u=0}^2 2^(bu). This is the combined normal plus quotient-S3 marker weight from the six-receiver proof, (sealed a37 joint proof SHA 1bfb47684cf22a62dc9ab5e20373ca08f33e4e9e98b3d72c6cfdb207c46ffdeb), with its base C/P distinction and no assumption that P splits over C. The marker is *not* sharpened or inferred from numerical rows in this packet.

At each pair (c,z) of inflation kernel and base central elementary Frattini dimensions, use exact good(d,6,c) and fund at
    good(d,6,c) ≥ 8·M·2^(6c) |GL(d,2)||GL(6,2)| Gaussian(z+6,6).
The variable-fibre collision count from the a38 six-receiver proof (SHA 2ca65374bb94aaa973973c7d5b352469338123cdfbf1899dd4f22f6dd6364a63) is unchanged. Within one rank it charges all funded (c,z) cells together, not separate supplies. In unfunded cells charge M times min(B_c,F_z) just as in the a39 weighted zero-terminal tower; use the verified pureweighted recurrence from the exact pinned a39 normal source SHA 0145e2f955347fe0635699a8c01ff3ff9a2ed8b647867d8e7288e394f5b8a326. The bundled Python receiver pins both inputs, guarding integer powers in that weighted recurrence, and reports per-rank bit upper bounds of summed exceptional demands. For a cell whose inexpensive M·B_c has bit length less than clean−30, the code uses B_c directly instead of evaluating F_z, a valid outward-only simplification. Otherwise AST-guarded pureweighted is evaluated. No floating operations occur in the weighted part. At ranks outside 10..16, use the unchanged generic rank-specific BNV / uniform receiver upper; at each prescribed rank take one of these two valid estimates, not two additive counts. Then select the better of the funded rank method and the absolute relative-centralizer method for each r.

## Clean join

Use the exact dyadic no-split clean logarithmic lower as in the 55–79 proof; high-defect and fresh old weighted-four and combined intermediate/unfunded populations are summed by max log plus two bits. Check a further 3 bits so that this single absolute demand also fits the simultaneous factor eight. The disjoint split marker and unused cyclic target give strictness. The finite nine joins the independent 55–79, 80–383 and ≥384 bounds, as well as the previously certified a≤45 rows if the whole archive is in scope. Neither a proof of Erdős #1160 beyond this near-dyadic subfamily nor an end-to-end Lean result is implied.

## Exact replay

Run `python3 receivers.py pinned-low/control.py a39/normal-residual.py > RECEIVERS.log`, then `node control.js RECEIVERS.log`. The first source pins both prerequisites, including exact old marker data and pure weighted definitions. The second pins the fresh receiver receipt SHA a4580a978b75c7118b1d58209a12397c4effe5391797b20674b8ce52f6593087. The first checks 15,828,580 integer powers in the weighted recurrence. The second enumerates 14,967 leading-map triples, 39,403 integral block options, and 218,106 finite base rows. After the factor-eight and combined residual-bit overcount, joint margins for a=46,…,54 are 16,46,76,31,103,79,48,23,96 bits. At the minimum a46 the exact clean lower is 7181, revised old upper 6798, high upper 6543 and combined remaining-demand upper 7160. All margins are strictly positive. No remote actions or Lean verification form part of this proof.

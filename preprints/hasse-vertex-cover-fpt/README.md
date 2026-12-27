# Counting linear extensions by Hasse vertex cover

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDecode.lean) · [Research report](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/) · [Verification](../../VERIFY-187.md)

The input is the strict comparison matrix of a finite labelled poset. The algorithm finds a small cover of the Hasse edges, enumerates its compatible orders and counts ordered gap words by a recurrence on type populations. Integer perturbations allow the recurrence to work on singular zero-one matrices.

The paper gives a deterministic fixed-parameter bit-time argument for the exact count, parameterized by the minimum Hasse vertex-cover size. Lean proves that an executable Boolean-list evaluator returns the exact count. It bounds [algebraic stages](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCost.lean), coefficients and reconstruction fractions. The [TM2 translation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStackCode.lean) preserves transition counts for Boolean stack code. Stack code with proved transition bounds covers the core orders, the type census, word arithmetic, determinants and the [grid filter](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridFilter.lean). Its tables, grid size and width are [laid down](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridSize.lean) from the core length and the number of labels. Verification of the full stack implementation and its uniform time bound remains open.

**Tranche 46 is PARTIAL, UNVERIFIED.** The proposed [stack program](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreDispatch.lean) computes a greedy Hasse cover of size $h$ from the input. It skips interpolation when the cover is empty or contains all $n$ labels. In the first case the census factorial gives $n!$. In the second, [each surviving order](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFullOrder.lean) is already a complete extension and contributes one. Only $0<h<n$ uses the [original interpolation stage](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedController.lean).

For $L=n^2+n+1$ input bits the proposed budgets through halt are $285(n+1)L^2$ on antichains and [$(51+238(2k)^{2k})L^3$ when $h=n$](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFullTime.lean). The latter uses $n=h\le 2k$ to pay for all $n^n$ trials. The [uniform bound](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchTime.lean) is $C(k)(n+1)^8$ for a primitive-recursive factor $C$ and every valid cover bound $k$. The [size audit](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInputClock.lean) uses $3(n+1)^2\le 4L$ and $7(n+1)^2\le 8(L+1)$. The latter gives $(8/7)^4 C(k)(L+1)^4$ under the [original convention](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean).

The proposed [halt time comparison](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProperClock.lean) covers every input with $0<h<n$. If $q$ orders of the core respect the comparisons, the original program takes $t$ transitions and the adaptive one takes $t+q(3h+5)$. Both include the full interpolation calls. The proof no longer assumes successful segment checks.

At least one core order survives. Each reconstruction uses $a\ge n+1$ retained points and $a^2$ pair multiplications at width $W\ge8(n+1)^3$. The proposed lower bound is $4a^2W^2\ge256L^4$ per order. One edge and arbitrarily many isolated labels force this branch at $k=1$. Thus [exponent four](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMachineDegree.lean) would be the least natural exponent for each of these two machines. Other algorithms could be faster.

The [proposed replay](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAutomaticReplay.lean) takes only the input and tries budgets $1,2,4,\ldots$ until it succeeds. For empty and full cores it runs the adaptive program through halt. For $0<h<n$ it replaces each interpolation by convolution, checks the incoming stacks and records the distance, tuple index and subtotal. If $s$ counts the original program's ordinary transitions through halt, the proposed [minimum budgets](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSearchCutoff.lean) for this search are $s$ and $s+q(3h+5)$. These figures exclude the observer's own work.

The [literal clocks](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReplayTimes.lean) also use doubling. A separate [standalone run](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCallClock.lean) measures each omitted call in the proposed time formula. No literal interpolation has been observed through halt. On a proper nonempty core the [proposed lower bound](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReplayBarrier.lean) exceeds $2^{2422}$ transitions for either complete run. For one edge and one isolated label the Python model matched 12 checkpoints through step 47,835 of interpolation against both controllers.

The [checkpoint observer](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCallCheckpoint.lean) selects a call by its position in the automatic schedule, runs the original interpolation for a chosen number of steps and resumes either compiled controller. Number the calls from one through $q$. At the same point in call $i$, the adaptive controller has already paid $i(3h+5)$ extra transitions. The proposed [remaining time](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseResumeHalt.lean) for the adaptive controller includes $(q-i)(3h+5)$ extra transitions. In the last call both remaining times agree. The Python model checked all 19 call prefixes in seven examples and separately ran from each reconstructed return to the next call or halt. Each reconstruction used convolution.

Tranche 42 splits a call into the time $p_i$ to prepare all its sample records and the [time $J$ to reconstruct the coefficient](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReconstructionTime.lean). Every compatible order extends to a full extension, so the coefficient is positive. The signs in the final division depend only on the parity of the number of pairs of retained nodes. This gives one proposed $J$ for every order. The [original time](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecordClock.lean) becomes $s+\sum_i p_i+qJ$. For one edge and an isolated label the Python calculation gives a 745-digit $J$. From the last sample record, [either controller](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecordResume.lean) would need $J+2656$ more steps. The time to produce that record is still unknown.

Tranche 43 separates [record production](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProductionTime.lean) into the grid, the individual point calls and a common charge. At each point $t$ on a nonempty core, the [recursive computation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRootClock.lean) starts with a packed census and unit slot multiplicities. Setup and release cost $(9n+10R)W+20n+27R+20h+36+t$ steps, where $R=h+(h+1)^2$.

Put $x=n+1$ and $W=8(d_hx)^3$. The [proposed time per order](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProductionGrowth.lean) to produce all records **excluding the recursive calls** is $108d_h^3x^5+O_k(x^4)$. This part alone exceeds $2^{1216}$ steps when $0<h<n$. For one edge and one isolated label, the tranche 43 [Python calculation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_production.py) fixes 336 of its 381 digits using an upper bound on the grid. The literal grid and recursive times remain unmeasured.

Tranche 44 asks which runs an observer has to time. The proposed [grid clock](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridClock.lean) takes just $h,n$. At a retained node $t$, the [recursive clock](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIndependentRoots.lean) also needs the type census. It can start without the other nodes or any previous return words. The observer can [reuse a duration](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCensusClock.lean) when two orders give the same census. For two disjoint three-label chains the six orders of the greedy core yield only two censuses. The machine still pays for all six calls.

For one edge and an isolated label the [grid calculation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid.py) pairs opposite determinant signs to count the bits drained by the zero tests. The resulting interval fixes 366 of 381 digits in the predicted record time excluding recursion. The interval is a Python result. The original interpolation has yet to be run through halt.

Tranche 45 splits the [grid time](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridVisits.lean) into size preparation, table construction and independent minor sweeps. Adding a label at fixed $h$ adds one point and $R$ bits to each old word. Each negative determinant gains $R$ set bits. For $h=2$ the [Python model](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_growth.py) computes the change in grid time without summing the bits at all 60 million old points.

If [each type occurs at most once](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitTargets.lean), the shifted targets never exceed one. The solver still fills the initial bank and closes it, but skips every successor system. For one edge with one isolated label the [Python prediction](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_unit_clock.py) is $5688W^2+206049W+839536$ transitions per recursive call at a retained point. With the grid interval this fixes 730 of the 745 leading digits of the predicted time through halt for either program. The absolute grid time and the full Lean proof of the recursive clock remain open.

Tranche 46 proposes a [clock for repeated targets](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFinishClock.lean) from the filled initial bank to the answer. It times the two-table computation at each cell and the final dot product separately. For a negative system determinant, [signed division](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleDivide.lean) costs an extra $2(W+1)$ per divisor and another $2(W+1)$ per nonzero quotient.

For one edge with two isolated labels, the [Python calculation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_clock.py) finds 168 divisors and 24 nonzero quotients per successor level. It fixes 1,029 of 1,044 digits of both predicted halt times. The unknown grid contribution cancels from predicted changes as the number of isolated labels goes from one to four. The [small examples](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_replay.py) use formulas for determinant and division time.

The [verification record](../../VERIFY-187.md#tranche-46-repeated-targets-and-signed-division) distinguishes the coordinator's **VERIFIED PARTIAL** tranche 45 receipt for 40 modules from the pending 356-module compilation, axiom audit, kernel replay and executable checks on bakkie. The [PDF](paper.pdf) is the coordinator's four-page tranche 45 build. The [source](paper.tex) awaits a rebuild.

## Reproduction

For the cached Tectonic 0.17.0 route, run in this directory on the build host

```sh
SOURCE_DATE_EPOCH=1797292800 tectonic --only-cached --untrusted paper.tex
```

## Citation

```bibtex
@misc{hasseVertexCover2026,
  title = {Counting linear extensions by {Hasse} vertex cover},
  year = {2026},
  month = dec,
  howpublished = {Research preprint, math-proofs, PR 187}
}
```

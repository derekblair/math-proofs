# Unweighted perfectly mixing quasirandom majority graphs preserve exact circuit counting

**Status.** Written construction and exact finite replay; neither novelty nor full Lean formalization established. This strengthens the earlier weighted mixing reduction. It is not a faster SAT algorithm, a circuit lower bound, or a solution to P versus NP.

## Theorem

Given any Boolean circuit C on n >= 1 inputs, with s fan-in-at-most-two gates AND, OR, NOT, copy, and constants and depth d, and any rational 0 < epsilon <= 1, construct one directed 0/1 adjacency matrix A of order N = poly(n+s,1/epsilon), with loops allowed, and a designated output vertex. Each row and column has degree N/2. Put P = 2A/N and U = J/N. Then

    P^2 = U,   ||P-U||_2 <= epsilon.

Moreover, the same construction can achieve ||P-U||_2 <= (2+sqrt(2))*sqrt(24/N), the optimal asymptotic order N^(-1/2) for any binary half-regular perfect two-step mixer.

The second condition is the operator norm, hence controls all nontrivial singular values, not merely eigenvalues. Use synchronous ordinary majority (at equality retain the previous bit, including when a loop is present). There are n+1 restrictions of initial states, each with exactly the same n free coordinates, all other coordinates fixed. At time T = max(2,d+1), each restricted trajectory is at a fixed point. If F_t counts the free assignments whose designated output vertex is 1 at that time under restriction t, then

    #SAT(C) = sum_{t=0}^n (F_t - sum_{h=t+1}^n binom(n,h)).

The adjacency and designated vertex are independent of t. An arbitrary Boolean circuit over a fixed bounded-fan-in complete basis can first be compiled to this gate set with constant-factor overhead. Arbitrary polynomial-bit integer threshold circuits can first be compiled to Boolean arithmetic circuits (polynomial size; no assertion that the original threshold depth is preserved). Thus this is an exponent-preserving exact-counting Turing reduction in the number of genuinely independent initial bits, not in the total number of graph vertices. Additive error eta in each normalized F_t/2^n gives error at most (n+1)eta in the normalized circuit count.

## Local 24-vertex gadget

Let Q = {-1,1}^3 with coordinate functions u_1,u_2,u_3, and let each block consist of three copies of Q. For each source copy define the two sign functions r_0 = u_1 u_2 and r_1 = -u_1 u_2 u_3. They have zero sum and are orthogonal to each u_j on Q. A block-to-block signed matrix E_{ij} has, for source copy k=1,2,3, entries

    E_{ij}(v,(k,q)) = u_k(v) sigma_{ijk} r_{b_{ijk}}(q),

where sigma is +/-1, b is 0 or 1, and u_k(v) ignores which target copy contains v. All entries are +/-1. Every block row and column sums to zero, and E_{ij}E_{jh}=0 for every triple, independently of all choices, by the stated orthogonality. Therefore the full signed matrix E satisfies EJ=JE=0 and E^2=0. Set A=(J+E)/2. A is literal 0/1, has the claimed degrees, and A^2=(N/4)J, giving P^2=U. In this exact mixer loops cannot in general be forbidden: since the only nonzero eigenvalue of A is N/2 with multiplicity one, trace(A)=N/2, i.e. exactly half the vertices have loops.

For Boolean sign s=+/-1, use the balanced encoding e_s on each of the three copies, with

    e_s(q) = 1[s u_1(q)+u_2(q)+u_3(q)>0].

It has four ones per copy; its r_0 projection is zero and its r_1 projection is 2s. Indeed the signed majority of three signs equals (s u_1+u_2+u_3-s u_1u_2u_3)/2; direct orthogonality gives the coefficients. All coordinates with u_1=1 and u_2=-u_3 read out s as a Boolean bit. Under synchronous majority, the signed decision score at a vertex is

    2(Ax)_v - N/2 = Delta + (Ex)_v,
    Delta = |x| - N/2.

On the balanced slice Delta=0, a block with coefficients (a,M0,M0), M0=4, and 0<|a|<8 produces e_sign(a), since opposite u_2,u_3 leave only a u_1, while equal ones dominate. If a=0, the same rule preserves an already encoded e_s by inertia. This is the only intentional tie mechanism; do not substitute strict or weak ties-to-ones majority.

## Circuit compiler

Take B active blocks: 2n raw input and pad blocks, n input-memory blocks, two anchors, one per circuit gate, and optionally a dummy block so B is even. An output that is directly an input can be given a copy gate or read from its input-memory block. The two anchors, gate blocks and optional dummy initially have encoding e_+; memory blocks start e_-. In all targets other than spectators, source copies 2 and 3 use +r_1 from both anchors, +r_0 elsewhere among active sources, producing coefficients 4 and 4. (Raw blocks' copies 2 and 3 are initially all-ones and all-zeros respectively, so their projections vanish.) All spectator-source choices are specified below.

Let q0=(1,1,1), for which r_0(q0)=1. In the first copy of raw input block i, q0 holds free x_i and all other positions are zero. In the first copy of raw pad block i, q0 holds fixed y_i and all other positions are one. Copies 2 and 3 in both raw types are full and empty respectively. Restriction t fixes exactly n-t of the y_i to one. Thus the sum of the first-copy +r_0 projections over all 2n raw blocks is sum_i x_i + sum_i y_i - n = |x|-t = Delta; the total initially occupied vertices in the raw blocks equal 24n+Delta. All nonraw active blocks are balanced and the initial spectators come in equal all-zero/all-one pairs, so this is also the full initial Delta.

Every active target's first-copy raw-source mode is +r_0, except memory block i, whose mode is +r_0 on raw input i and -r_0 on all other raw blocks. On the slice Delta=0 the latter yields 2x_i. No other active source is read with r_1 for memory targets' first coefficient; thus the first update yields e_+ if x_i=1, and e_- if x_i=0 by inertia. Each raw target, anchor and dummy reads +r_1 from anchor 1 into its first coefficient, and +r_0 from other nonraw active blocks. It therefore outputs e_+ on the first update, and stays there. Raw sources now have zero r_0 projections, including at all memory targets. The memory targets have a=0 and keep their encoded bit forever.

For a circuit gate, let L(g)=sum_j w_j g_j + b, with g_j +/-1, w_j +/-1, b in {-1,0,1}. AND uses g1+g2-1; OR g1+g2+1; NOT -g1; copy g1; constants +/-1. Repeated identical parents can be simplified before compilation. All these scores are nonzero on Boolean inputs and magnitude at most 3. In the first coefficient use w_j r_1 from each parent (memory or prior gate), b r_1 from anchor 1 when b nonzero, and +r_0 from all other active sources. On the balanced slice the output has a=2L in [-6,6] excluding 0, so the gate's Boolean value is updated correctly; early updates simply evaluate whatever encoded parent values were present. After d+1 updates all gates are correct and stable by induction on depth. All active outputs remain balanced after every step, while on this slice every spectator retains its original all-zero or all-one state, so Delta remains zero.

## Off-slice collapse: amplify only the global imbalance

Choose a power of two M_b >= 5B+2 as total block count. Its M_b-B spectator blocks come in pairs, initially one full and one empty. Write L=(M_b-B)/2 > 2B. Every spectator target chooses +r_0 from every copy of every active source. Every spectator source uses r_0 (with signs below) in all targets. At the first update its only possibly nonzero coefficient is the first, equal to Delta. The score is Delta(1+u_1). At Delta=0 the spectator state remains unchanged; when Delta>0 a spectator pair increases its occupied count by 12 and when Delta<0 it decreases by 12. Indeed the originally empty block partially fills or the originally full block partially empties on the half with u_1=1. Its other half retains old state. Every spectator state after this update is full, empty, or the indicator of u_1=+/-1 on each copy. All these are annihilated by both r_0 and r_1. The active blocks' new total can differ from half by at most 12B. Consequently the new Delta has its original sign and magnitude at least 12(L-B)>12B. At the next update each active source contributes at most 12 in absolute value to any row of E (three balanced sign functions on 8 vertices, projection magnitude at most 4 per copy). Spectators contribute zero, so |Ex|<=12B and the global imbalance dominates strictly at every vertex. All vertices become 1 when |x|>t and 0 when |x|<t. Consensus is a fixed point. This proof does not assume anything about the active blocks' off-slice first update.

Thus at T the output is exactly 0 below the slice, C(x) on the slice, and 1 above it, giving the claimed binomial subtraction. T may be replaced by any later time.

## Strong singular-value quasirandomness without affecting computation

For every spectator source j and every target i, choose the same sign (-1)^{<i,j>_2} in all three source copies, with zero-based block labels in [0,M_b), and always r_0. These are entries of the Sylvester/Walsh Hadamard matrix H. The chosen signs do not change any projection used in the proof, including off-slice spectator states.

Split E into active-source and spectator-source columns. The former has Frobenius norm 24 sqrt(M_b B). The latter is the corresponding column submatrix of H tensor K, where K is the fixed 24x24 sign block with +r_0 in all three copies. Since H^T H=M_b I, and ||K||_2 <= ||K||_F=24, this part has operator norm at most 24 sqrt(M_b). Padding columns by zeros does not change either bound. Thus

    ||P-U||_2 = ||E||_2/(24 M_b)
             <= sqrt(B/M_b) + 1/sqrt(M_b).

It suffices to choose M_b >= 4(B+1)/epsilon^2 in addition to the earlier majority-collapse requirement; rounding up to a power of two only doubles the size. If desired, for any fixed c<1/2, choose M_b satisfying M_b^(1/2-c) >= 24^c(sqrt(B)+1), still polynomial in B. This yields ||P-U||_2 <= N^(-c). No assumption that the stronger optimal O(N^-1/2) is attained for growing B. The exact two-step mixing property holds for all these choices.

## Optimal-order singular bound via sign-flip paths

The preceding simple construction has a large row-coherent active-source contribution. We can eliminate it without losing the off-slice collapse. Let R be a power of two >= max(2B+1,B^2), optionally enlarged by any polynomial factor, and L=2n+1. Use a total M_b=B+2RL blocks, including one full/empty spectator pair for each (h,t1) in [0,R) x {0,...,2n}. For the two spectator targets in a pair, the incoming active-source sign in every copy of source j is

    S_(h,t1),j = (-1)^{<h,j>_2} * (-1)^{1[j<2n and j<t1]}.

Use r_0 in all these modes. Incoming active-source modes at active targets are unchanged. Spectator-source modes at every target still use r_0 with the Walsh signs from a Sylvester matrix of order K, the smallest power of two >= M_b (take the leading M_b rows and the corresponding spectator columns); K<2M_b unless M_b itself is a power of two.

At first update, the spectator coefficients are (a_(h,t1),0,0), where a is the signed sum of the raw first-copy projections z_j, each in {-1,0,1}. As t1 increases from 0 to 2n, exactly one sign is flipped per step, so this integer sum goes from a to -a with increments of magnitude at most 2. Some t1 on every such path has |a|<=1. The pair's decision score at a vertex is Delta+a u_1. If Delta>0 and |a|<Delta both blocks become full, increasing their combined occupancy by 24; if |a|=Delta>0 the increase is 12 due to ties; if |a|>Delta both blocks become the same half-full indicator with no net change. When Delta<0 the decreases are symmetric. For Delta=0 there is no net change whatever a; the full/empty pair either stays as it was (a=0) or becomes two identical indicators, and remains globally balanced. In all cases the new states are among full, empty and indicator u_1=+/-1, so projections vanish. Thus if Delta is nonzero every path has at least one favorable pair (|a|<=1<=|Delta|), no pair opposes the imbalance, and there are R>2B paths. The resulting Delta_1 has magnitude >=12(R-B)>12B and the rest of the off-slice collapse proof is unchanged. On the slice, all spectators retain their new states by inertia after the first step because all active-source r_0 projections vanish; the total remains half, and they are invisible to the active computation for all time.

For each fixed t1, the B columns of S over all h are mutually orthogonal with squared norm R: multiplying fixed columns of the leading R x B submatrix of the Walsh matrix by signs preserves orthogonality. Stacking all L copies and duplicating rows for each spectator pair gives squared column norm 2RL=M_b-B. The spectator-target, active-source submatrix of E is exactly this sign matrix tensor K0, where K0 is the same fixed all-r_0 sign block. Its norm is <=24 sqrt(M_b-B). The active-target, active-source square has norm <=24 B by its Frobenius bound. The spectator-source columns have norm <=24 sqrt(K) <=24 sqrt(2M_b). Extend each piece with zero entries and use the triangle inequality:

    ||P-U||_2 <= (B+sqrt(M_b-B)+sqrt(2M_b))/M_b
              <= (2+sqrt(2))/sqrt(M_b),

since M_b>=B^2. Equivalently the norm is <=(2+sqrt(2))*sqrt(24/N). Increasing R if necessary for a specified epsilon preserves polynomial total order. Conversely for every binary adjacency of degree N/2 with P^2=U, E=2A-J is nilpotent of square zero and has N^2 unit-squared entries. Its image is contained in its kernel, hence rank(E)<=N/2. The operator norm is at least its Frobenius norm divided by sqrt(rank), giving ||E||_2>=sqrt(2N) and ||P-U||_2>=sqrt(2/N). Thus this explicit deterministic compiler attains the smallest possible asymptotic singular-norm order (no claim of the optimal constant). The selector-path padding increases N polynomially but never increases the n independent free coordinates.

## Constant-depth extension and iterated circuits

The two anchors are only a convenient bound for binary gates. For a gate with distinct parents and signed unit coefficients and constant integer offset b, assume the integer score is nonzero on every input. Reserve H fixed-plus anchor blocks with H>=|b| and 2H>|L| uniformly over all gates. Use +r_1 on all H anchors for each of copies 2 and 3, giving coefficients 2H,2H. In copy 1 use signed r_1 from |b| anchors to implement b, and the preceding parent rule. The local dominance argument applies whenever |a|=2|L|<4H. In particular unbounded fan-in ordinary majority gates (choose integer offset 0 for odd fan-in and +1 for even fan-in with ties-to-one) and NOT/copy gates are handled in the original depth. Add the same first-step preprocessing and spectator construction, with the enlarged B. If weights are polynomially bounded, clone each signal block sufficiently many times, initializing and updating the clones identically, and use the appropriate number with positive or negative r_1, and additional anchors for the bias. Adjust integer thresholds to eliminate ties; after wire duplication and anchors this gives polynomial order and keeps depth. This handles TC0 circuits written with unweighted majority and NOT directly, with time T=max(2,d+1).

For already encoded initial states there is no need for raw blocks or input preparation. Drop the raw/memory construction, initialize all signal blocks with e_s, and choose the first-copy parent rule for each signal block from a potentially cyclic synchronous threshold network with bounded integer weights. Anchor blocks stay e_+; spectators retain their initial full/empty pairs. The resulting majority graph restricted to these states is conjugate to the synchronous threshold network at every step, while satisfying both mixing properties. In particular let C be a Boolean circuit implementing addition by one modulo 2^n on n bits, layer it (copy wires as needed), and wrap the last layer into the n input registers. Every d+1 steps the register vector advances by one modulo 2^n, irrespective of intermediate-layer initialization. The finite network eventually enters a cycle; sampling its register vector at that cadence implies its period is at least 2^n. Its graph order is polynomial in n and 1/epsilon. This is an existence consequence, not an exact count improvement; the replay below tests the feedforward reduction rather than that asymptotic period bound.

## Context / limits

Ordinary majority circuit simulation is not new: see Moore, *Majority-Vote Cellular Automata, Ising Dynamics, and P-Completeness*, https://arxiv.org/abs/cond-mat/9701118 and *PSPACE-Completeness of Majority Automata Networks*, https://repositorio.uchile.cl/bitstream/handle/2250/136835/PSPACE.pdf. The latter also explains tie-preserving majority and known circuit simulation. Williams's exact counting and lower-bound transfer are at https://theoryofcomputing.org/articles/v014a017/; Chen–Tal–Wang 2026 bounded-size CAPP at https://eccc.weizmann.ac.il/report/2026/039/. Those results do not establish the unrestricted exact-counting algorithm desired here. A hosted primary-literature search on 2026-12-05 for directed 0/1 two-step uniform mixing and majority circuit simulation found these related works; no exact priority claim is made. Direct Google returned inaccessible on the exact public-keyword query; a full Lean proof remains outstanding. Perrot and Rolland, https://arxiv.org/abs/2602.13511v1, study directed majority-network density classification and related complexity, but the cited abstract alone is not evidence for or against the exact spectral/counting claim. This is a reduction showing that even extremely fast linear random-walk mixing and asymptotic singular-value quasirandomness do not automatically simplify nonlinear exact counting; it does not prove a lower bound or rule out a future fast algorithm.

## Exact replay

The separate initial version `unweighted-spectral-mixer-replay.cjs` independently tested 48 Boolean circuits, all 6,144 restricted assignments, 36,864 time steps, 138,816 encoded-block checks, 56,623,104 literal 0/1 neighbor-entry contributions in the direct dense replay, all 2,359,296 entries of the 4,096 literal block products, and 21,504 Hadamard inner products. It checks the simpler initial Walsh construction, not the optimum-order selector-path extension.

The stronger `optimal-order-mixer-replay.cjs` checks 25 circuits, 100 restrictions, all 1,600 assignments, 2,840 active updates, 2,287,104 spectator-pair update lookups from literal physical majority rules, 226,816 favorable sign paths, 36,864 local product factors, 1,215 exact selector-column Gram entries, and 2,021,760 active local-score coordinates. It uses both the smaller semantic selector family and the B^2-padded optimum-order family. The singular norm bound is a written deduction of the Gram identity, not a floating-point test. Neither replay is a Lean certificate.

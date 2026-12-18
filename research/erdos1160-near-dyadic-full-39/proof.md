# Erdős #1160: full finite a=39 from weighted central quotients and Jordan-pair lifts

This packet verifies g(3·2^39)<g(2^41) using the established complete finite allocation and exact bounds. It requires the published a=38 variable-fiber receiver and a=36 pure weighted tower proof. It is not an all-exponent theorem or a Lean formalization. No degree-64 quotient classification is required.

## Lift every projected transposition rank, not only zero

For one fixed underlying (N,σ) representative, write V=N/Φ(N)=S⊕W^t. Its projected transposition has an involution on S of rank rr=rank(τ_V−1) and a σ-inverting semilinear involution on W^t. The number of possible projections is at most
  Gaussian(s,rr)·Gaussian(s−rr,rr)·|GL(rr,2)|·|GL(t,4)|/|GL(t,2)|.
For the binary factor, choose image of τ_V−1, then a kernel containing it, then the isomorphism from the quotient by the kernel to the image. This counts every square-zero endomorphism of the indicated rank. The moving factor is Galois descent as in the previous proof.

For each prescribed projection, choose a Jordan basis on S with rr pairs x_i,y_i satisfying τ_V(x_i)=x_i+y_i and τ_V(y_i)=y_i, and the remaining s−2rr fixed basis elements. Choose fixed σ-lifts g_i of the x_i and fixed σ-lifts of the singletons. Also choose one lifted generator from each F₄ line in a fixed moving basis. First fix a possible w=v²∈C=C_N(σ), at most 2^(s+x) choices. Record the images τ(g_i) and the images of the singleton lifts (at most 2^x each in their prescribed fixed cosets), and record the t moving generator images (at most 2^(x+2y) each). The missing y_i lifts need **not** be chosen in advance: the recorded data determine
  h_i=g_i⁻¹τ(g_i),
which is σ-fixed and projects to y_i, and then
  τ(h_i)=τ(g_i)⁻¹·Inn(w)(g_i)
is forced from τ²=Inn(w). The σ-translates of the moving generators have forced images from τσ=σ⁻¹τ. Now g_i,h_i, the remaining fixed singletons, and the moving reps and translates project to a basis of V, hence generate N. Two actual pairs (τ,w) with the same recorded data therefore coincide. This shows the precise all-rank upper
  2^[(s−rr)x+t(x+2y)+s+x]
per projected involution. The saving rr·x is on the *joint* lift count; the argument fixes w first and makes no claim of the same bound for unconstrained τ alone. It does not assume a splitting, a stable historic tower, or a τ-dependent normalization. Multiply by the entire underlying normal (N,σ) count, and compare by minimum with the existing direct S₃ bound in the same bin. There is no further center gauge division on this new factor.

## Use the pure terminal-weight upper for the high-z exception

The six receiver, target collision weighting, mark bound M_d, and old-four factor-two sharing carry over from a=38. Now the base order is 2^35, target order 2^41, clean reserve rank27, and shared target ranks d=10,…,26. For each base B₀ with parameters (d,c,z) use the same exact receiver inequality from a=38. For its unfunded term, retain B_c from the elementary Frattini-quotient argument. Improve the independent B_z by using F_z(d,e−z) instead of the raw tail. Here F_z(d,j) is the previously proved weighted pure Frattini count
  F_z(d,j) ≥ Σ_Q 2^[z·dim H²(Q,F₂)],
summed over unmarked groups Q of order 2^(d+j) and rank d. Indeed the intrinsic T₀=Ω₁Z(B₀)∩Φ(B₀) is central elementary of dimension z and Q=B₀/T₀ has rank d. Over each Q the number of central extension classes of Q by T₀ is 2^[z·dim H²(Q,F₂)], without even dividing by kernel automorphisms. Thus F_z upper-bounds the number of such base B₀. It uses the known normalized pure-group upper and its terminal monotone weight, **not** fixed-c or center assumptions about Q itself and not a τ-marked type count. Charge M_d·min(B_c,F_z(d,e−z)) for each unfunded (c,z). This remains safe even for an impossible pair. The receiver loads the verified pureweighted definitions from the SHA-pinned normal source, not its runtime row, and asserts integer powers during this extra workload.

The exact high-(c,z) residual is 3995 bits; raw z-tower estimates would have left rank11 too large. The old-four doubled shared-rank replay gives L bit length4160 and splits (10,15),(11,18). The normal mask s=12,…,22 (all actual C ranks in 10..26) and S₃ mask s−rr≥10, s+5≤26, both with t+y=2, follow exactly as before. Residual normal upper has 4319 bits; residual S₃ has 4280 bits. The exact joint strict test is
  2Z[(1<<4160)+(1<<4319)+(1<<3995)+S] < Y
at reserve floor4370, with exact S and exact Y,Z. This allocates all residuals simultaneously alongside the rank-specific receivers, not by adding independently strict inequalities. Other branches, disjoint split marker targets and the unused cyclic target are unchanged.

Run `python3 six-receiver.py /path/to/pinned-uniform-low/control.py normal-residual.py`, then `python3 power-audit.py normal-residual.py` and `python3 power-audit.py s3-residual.py`. Source hashes and exact receipts accompany the packet. No remote writes are part of the proof.

### Final exact receipts
The normalized total upper has floor(10^24·Z·total/Y)=296309305 and passes the strict integer inequality. The weighted z receiver checked 5,481,974 powers, normal 121,144,710, and S₃ 83,673,436. The low/controller hashes are checked by the receiver and listed with the packet. The old raw high-(c,z) numerator at rank11 would exceed the reserve without the weighted z term; the new weighted upper is the actual certified split.

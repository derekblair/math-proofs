# Cofactor 7: exact tower and high-defect allocation

This is a subpopulation result only, not the full inequality. Let G have order 7·2^a and N=O₂(G). Burnside gives solvability. The quotient G/N has O₂=1, so its nontrivial Fitting subgroup is C7; self-centralization embeds the remaining quotient into Aut C7. Hence G/N is C7 or D14, and k=log₂|N| is a or a−1. Choose σ of order seven. In the D14 branch the Frattini argument on the preimage of C7 gives a normalizing transposition lift v. Its automorphism τ inverts σ, and w=v² belongs to C=C_N(σ). No split over the 2-kernel is assumed.

Over F₂ write W,U for the dual moving irreducibles with residue orbits (1,2,4),(3,5,6). The labels used below refer to H¹ or kernel-dual characters. Tensor products are W⊗W=W+2U, U⊗U=2W+U, W⊗U=1³+W+U, and Sym²(W)=Sym²(U)=W+U. Adding residues gives the H² multiplicities on elementary head 1^s⊕W^t⊕U^u:
  fixed m=s(s+1)/2+3tu;
  v_W=st+t+u+binom(t,2)+2binom(u,2)+tu;
  v_U=su+t+u+2binom(t,2)+binom(u,2)+tu.
The replay verifies all identities by explicit eigen-residue enumeration on 729 heads. The factor 3 in 3tu is required.

Refine Φ(N) by elementary σ-irreducible central factors. Minimal normal pieces inside the relevant normal 2-group are elementary and entirely N-fixed (their N-fixed space is nonzero and σ-stable). Reading the tower backwards retains the head. The transgression subtracts one kernel-dual module in degree two for a Frattini extension. Add H¹⊗(kernel dual) and Sym²(kernel dual) to bound the other LHS terms. Thus degree-two increases are bounded by (s,t,u) for a fixed line, by (3u,s+t+u,2t+u+1) for moving dual W, and by (3t,t+2u+1,s+t+u) for dual U. Equivariant classes cost at most 2^m, 2^(3v_W), and 2^(3v_U), respectively. Coprime σ lifts are conjugate by the relative 2-automorphism kernel. Write x for fixed extension count, Y for total moving extensions (dimension three each), T=t+u, r=T+Y, and c=s+x=k−3r. Coprime lifting gives |C|=2^c. In D14 the moving H¹ factors are swapped by τ, so t=u. The total moving multiplicities in Φ(N) are also balanced, even when the chosen refinement is not τ-invariant.

In D14 count one GL(t,8) choice for the projected moving swap (the other half is forced by τ²=1 on the head). The binary part across all projected ranks rr has at most 16(s+1)·2^(s²/2) choices by the established Jordan rank Gaussian formula. Fix w first (2^c choices). Record the images of the s−rr fixed-head Jordan generators (2^x choices each) and t representatives on only one moving side (2^(x+3Y) each). The missing fixed partners g⁻¹τ(g) and their images τ(g)⁻¹Inn(w)(g) are forced. The recorded moving representatives and σ-translates generate one side of the head, their τ-images generate the other, and their second images are forced by Inn(w). Hence the generating set determines the lift. The resulting log multiplier is at most (2/3)k²+c+4+log₂(s+1), since s²/2+sx≤c²/2 and 3t²+t(x+3Y)≤tk≤k²/6.

In either branch initial m≤s(s+1)/2+3T²/4, either moving multiplicity ≤sT+T², and each moving step grows each moving multiplicity by at most s+2T+1. For a fixed/moving pair, whichever order occurs contributes at most 3T bits, counted just once. The base log per order is at most
  sxc/2 +(3/4)xT²+3cTY+3YT²+3(s+2T+1)binom(Y,2)
  ≤c³/8+(3/2)cr²+(3/4)r³+(3/2)r²,
using .75T²+3TY+1.5Y²≤1.5r² and 3TYr≤.75r³. With ρ=r/k the cubic becomes F(ρ)k³, F=1/8−9ρ/8+39ρ²/8−57ρ³/8. Its derivative is negative by its quadratic discriminant. For r≥(2/25)k, F≤F(2/25)=7819/125000. Use ≤3^k orders, (a+1)^5 parameter rows per branch, and the D14 multiplier. Both branches combined have high log upper
  (7819/125000)a³+(5/6)a²+9a+5.

At order 2^(a+3) use the established clean no-split quadratic forms count, parameters d+l=a+3, d−2l the residue in −3,−2,−1. For a≥128 both rejections are ≤1/4, from d≥(a+3)/2, l≥(a+3)/3, and the elementary dependence/polar estimates. Its log lower is at least l d(d+1)/2−d²−l²−1, which by direct expansion exceeds 2(a+3)^3/27−4(a+3)^2/9−1 and hence 2a³/27−a−3. The difference from the high upper is greater than a+3 for a≥128, by dividing by a² and comparing at 128 with monotone errors. Thus this high-defect subpopulation fits below clean supply divided by 2^(a+3) throughout a≥128. The other source populations are not claimed.

Replay node control.js for exact eigen/residue and scalar diagnostics. The polynomial comparison, not interpolation, is what proves the full stated high tail. Li–Qiao v3 already establishes eventual fixed-prime comparisons; no priority or Lean claim.

# Hand re-derivation of §N–§P (independent; from PROOF_K4D10.md text only)
Setting used: U={0..3}, G[U]=K4−F, out=Q∪W, N_out(x) ⊇ N^C_out(x), |N_out(x)| ≤ cap_x = Δ−deg_U(x), n_x=|N^C_out(x)|.
Vectors: ALL m with Σm = 44+|F|−e(Q), 0 ≤ m ≤ cap (verified: the "count" field of ext43.json equals this number for all 233 jobs, 784 total).
Monotonicity (all rules use only lower bounds of n, k_u fixed by labelling): closing m closes every n ≥ m. Realised n ≤ cap and
Σn ≥ need (C_in ≤ e(G[U])) so some m ≤ n has Σm = need: reduction to the vectors is SOUND.

## SL (x≁y): SOUND. A={a: xa∈C, a≁y}, B likewise. |A|,|B|≥3 ⇒ a~b ∀a∈A,b∈B (strong clique; a≠b since a≁y but b~y; x≁y,a≁y,x≁b). C8 x a1 b1 a2 b2 y b3 a3 x, 8 distinct vertices, all edges present. ⇒ common ≥ min(n_x,n_y)−2. No gap.
## Triple pigeonhole: SOUND. Both commons ⊆ N_out(v), |N_out(v)| ≤ cap_v ⇒ |N(x)∩N(y)∩out| ≥ c(x,v)+c(y,v)−cap_v.
## ext43 4-connector C8: SOUND. Greedy SDR with sorted r_(i) ≥ i; 4 U-vertices + 4 distinct outside vertices = 8 distinct.
   (Reproduced: my cycle test closes exactly the same 523 vectors / 151 jobs, leaves the same 261.)
## R1: SOUND. Cycle u a…b v [U-path v→u] u: j + (8−j) = 8; Q-path is a C[Q]⊆G path; connectors avoid the j Q-path vertices (slack j, Hall on r−s).
   Degenerate: u=v only with trivial U-path (L=1) ⇒ j=7. a=b, j=1 allowed (u,v ∈ lam(a)). No gap.
## R2: SOUND. (cover) C-edges ut, ab with u≁a,u≁b ⇒ t~a or t~b (t∈W so t∉{a,b}). (P7) t a…b t is C8 for a 7-vertex path. (U-path) u t a…b v…u: 1+j+(7−j)=8, slack j+1. Minimal-cover argument valid (cover is up-closed, badness up-closed).
   Existence of t: n_u > k_u ≥ #C-nbrs of u in Q. S=∅ allowed when E_u=∅ (then no contradiction; implemented). No gap.
## R3: SOUND provided t≠t' is guaranteed. Cycle u t a…b t' v…u: 2+j+(6−j)=8, slack j+2. The text does not say when t≠t' is guaranteed;
   my implementation applies R3 to (u,v) only if (u=v and w_u≥2) or (u≠v and max(w_u,w_v)≥2) with w=m−k_u. For u≠v with w_u=w_v=1 the unique W-neighbours could coincide: NOT applicable.
   (u=v: trivial U-path, j=5.) NOTE (documentation gap): R3 is the decisive rule — with R3 off 125 of the 261 residual vectors stay open in my implementation.
## R4: SOUND (deg_G(a) ≥ |lam(a)|+deg_C[Q](a); k_u ≤ |N_out(u)| ≤ cap_u).
## R5: SOUND (per u). Σ_t |S_t| ≥ (n_u−k_u)·min|S| over distinct W-vertices t; each b∈Q has ≤ Δ−|lam b|−deg_CQ(b) W-neighbours. Must NOT be summed over several u (a W vertex may serve several u) – my implementation is per u. In my runs R5 is redundant once R3 is on.
## STAR (§O): sound by hand, every witness checked:
 - preconditions hold for all 119 star vectors (n_0≥4, leaves ≥6 ⇒ c(leaf,leaf)≥4).
 - STAR-c: x a y b z 0 p q x (8 distinct: needs a∉{p,q}, b∉{p,q,a}, commons ≥4 ⇒ ≥2 and ≥1 left). OK.
 - STAR-d: x a y b z c 0 p x. OK. Consequence |P|≥2 ⇒ every P vertex has exactly one leaf nbr and it is the same leaf (my derivation; text says P ⊆ N(x)−N(y)−N(z)), |P| ≤ 9−max(c(x,y),c(x,z)); pm should be maximised over the choice of x (text: "max over x") – OK.
 - Consequences 1–8 each re-derived; they use only STAR-c/d, strong-clique with a C-edge 0p / xq, and explicit cycles of length 8 (6: 0 t b…b' t' 0 with 5-path = 2+1+5? vertices 0,t,5,t' = 8 ✓; t∈Z0,t'∈N^C(x): 0 t [4] t' x 0 = 8 ✓; 7: 0 p[7]0 or 0 p[6]x... =8 ✓; 8: 0 t [6] =8 ✓).
 - Degree bookkeeping in 3: "when only Z0 is forced, add L-labelled C[Q]-neighbours" is valid since Z0⊆Z is disjoint from L−Z; the symmetric statement (only L0 forced, add Z-labelled neighbours) is also valid; when BOTH are forced one may NOT add the L/Z-labelled neighbours (they may lie in L0/Z0) – text is correct there.
 - Item 5 uses |L0−Z0| ≥ |L0|−pm and |Z0|=n_0; both fine.
 - I did NOT implement star43's labelling rules; closure of the 119 star vectors in my run comes from generic R1–R5 alone, so STAR is not needed for the verdict (it is a redundant second route).
## §Q (|U|=5, 22 jobs): see LOG. 14 jobs (e=6) close by cap count 37>36; 8 at-cap vectors close (4 labelled R1–R5, 4 by U-only 8-cycle with 5 U-vertices).

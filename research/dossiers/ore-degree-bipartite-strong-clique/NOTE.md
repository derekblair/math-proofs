# Note (DRAFT, unreviewed): an improved Ore-degree bound for bipartite strong cliques

Status (2026-12-05): proof written; two independent computer certificates (cert.py exact rationals,
cert2.py outward-rounded interval arithmetic, different box geometry); two adversarial self-check
passes; independent adversarial AI review (verdict SURVIVES, minor notes folded in below). NOT
peer reviewed. The key observation (keep Δ(F) instead of Δ in one inequality of KMP's proof) was
first suggested in an AI brainstorm and then re-derived and checked line by line against
KMP arXiv:2607.02698 v1, Lemma 2.2.

**Credit / what is new.** The entire framework is Kumar–Mohar–Pragada's (KMP) proof of their
Lemma 2.2, plus the Faron–Postle (FP) reduction. What is new here is only: (i) in KMP's summation
leading to their (2.4) we bound f_x, f_y by Δ(F) instead of Δ(H), giving (2); (ii) we bound |E(F)|
by KMP's own one-step bound applied to F (as a function of Δ(F)), giving Step 3; (iii) the resulting
3-variable inequality (Lemma C) is certified by computer. Numbering: FP arXiv v1 Conjecture 1.8 and
Theorem 1.9 are cited as Conjecture 1.4 and Theorem 1.5 in KMP; below we use KMP's numbering.

## Setting
G graph, H ⊆ G, E(H) a clique in L(G)^2 ("strong clique"). σ_G(H) = max_{xy∈E(H)} deg_G x + deg_G y.
FP Conjecture 1.4 (Faron–Postle): H bipartite ⇒ |E(H)| ≤ σ²/4. Known: β = 1/3 (FP), β = 620/1987 ≈ 0.312028 (KMP).

**Theorem.** If H ⊆ G is bipartite and E(H) is a clique in L(G)^2 then |E(H)| ≤ β₀ σ_G(H)², β₀ = 2991/10000.

**Corollary** (FP Thm 1.9 = KMP Thm 1.5 with a = β₀ ∈ [1/4,1/3]). Any strong clique H: |E(H)| ≤ (1+β₀)/4 σ_G(H)² = 0.324775 σ²
(prev. 0.328012 KMP, 1/3 FP); hence ω(L(G)²) ≤ 1.2991 Δ². NOTE: the Δ-form is superseded if
Lu–Qiao–Ying–Song arXiv:2611.38638 (claimed proof of ω(L(G)²) ≤ 5/4 Δ², flag algebras + SAT) is correct;
the Ore-degree forms are not implied by a Δ-bound.

## Proof
Strong induction on m = |E(H)| over all pairs (G, H) (exactly KMP's frame). Base m = 0: trivial (0 ≤ 0). Base m = 1: σ ≥ 2, 1 ≤ 4β₀. Assume WLOG V(G) = V(H)
(passing to G[V(H)] keeps cliqueness for t = 2 and does not increase σ). Let σ = σ_G(H), Δ = Δ(H),
v ∈ X of H-degree Δ (bipartition X ∪ Y), A = N_H(v), C = N_G(v)∖A, B = V∖N_G[v], F = H[B],
B_X = B∩X, B_Y = B∩Y, h_x = |N_H(x)∩A|, f_x = deg_F x,
Π = |E_G(A,B_Y)| + |E_G(A,B_X)∖E(H)|.  Write E := |E(F)|, Δ_F := Δ(F).

KMP (2.1)–(2.3), verbatim:  |E(H)| ≤ Δ(σ−Δ) − Π + E.                                  (1)
[|E_H(C)| ≤ Δ(deg v − Δ); Σ_{a∈A} deg_G a ≤ Δ(σ − deg v); edges of H not in F meet N_G[v].]

**Step 1 (refined Π bound).** For xy ∈ E(F) (x ∈ B_X, y ∈ B_Y) every va (a ∈ A) is within distance 2 in
L(G) of xy; as x,y ∉ N_G[v] this forces ax or ay ∈ E(G), so
  Δ = |A| ≤ |N_G(y)∩A| + |(N_G(x)∩A)∖N_H(x)| + h_x.
Summing over the E edges of F, each y ∈ B_Y appears f_y times and each x ∈ B_X f_x times:
  ΔE ≤ Σ_y |N_G(y)∩A| f_y + Σ_x |(N_G(x)∩A)∖N_H(x)| f_x + Σ_x h_x f_x ≤ Δ_F Π + Σ_x h_x f_x,
using f_x, f_y ≤ Δ_F (KMP used the weaker f ≤ Δ). If E ≥ 1 then Δ_F ≥ 1 and
  Π ≥ (Δ/Δ_F)(E − S),   S := (1/Δ) Σ_{x∈B_X} h_x f_x.                                    (2)
**Step 2 (S bound).** Σ h_x ≤ Σ_{a∈A} deg_H a ≤ Δ², Σ f_x = E, h_x + f_x ≤ deg_H x ≤ Δ. With p = E/(Δ²+E),
q = 1−p: h f/Δ ≤ h f/(h+f) ≤ p² h + q² f (since (p²h+q²f)(h+f) − hf = (ph − qf)² ≥ 0), so
  S ≤ p²Δ² + q²E = Δ²E/(Δ²+E).                                                            (3)
Also S ≤ Σ f_x = E (h_x ≤ Δ), so E − S ≥ 0. From (1),(2): |E(H)| ≤ Δ(σ−Δ) + E − (Δ/Δ_F)(E−S), which is
nondecreasing in S; plug (3):
  |E(H)| ≤ Δ(σ−Δ) + E − (Δ/Δ_F) · E²/(Δ²+E).                                             (4)
If E = 0, |E(H)| ≤ Δ(σ−Δ) ≤ σ²/4 < β₀σ², done.
**Step 3 (bound on E).** F is bipartite, E(F) is a clique in L(G[V(F)])², E < |E(H)|, and
σ_F := σ_{G[V(F)]}(F) ≤ σ_{G[B]}(F) ≤ σ − Δ (KMP: each a ∈ A is adjacent to x or y, and A ∩ B = ∅).
Also Δ_F ≤ Δ (F ⊆ H) and Δ_F < σ_F. Apply KMP's one-step argument (their (2.1)–(2.7) and the p,q
step, with the induction hypothesis |E(F')| ≤ β₀ σ_{G[B']}(F')² for F' = F[B'], |E(F')| < |E(F)| < |E(H)|)
to F itself:
  E ≤ Δ_F(σ_F − Δ_F) + Δ_F² β₀ (σ_F−Δ_F)² / (Δ_F² + β₀(σ_F−Δ_F)²) =: Γ(Δ_F, σ_F).
(For E = 1 this holds trivially: Γ(1,σ_F) ≥ σ_F − 1 ≥ 1. For E ≥ 2 KMP's derivation applies verbatim;
it only uses that the bound β₀(σ_F−Δ_F)² for |E(F')| enters monotonically.) Γ(Δ_F, s) is increasing
in s > Δ_F, so E ≤ Γ(Δ_F, σ−Δ). Also E ≤ β₀(σ−Δ)² directly from the induction hypothesis.
**Step 4 (normalise).** t = Δ/σ, d = Δ_F/σ, ε = E/σ², s = 1 − t. Then 0 < d ≤ t, d < s, and
  |E(H)|/σ² ≤ Φ(t,d,ε) := t(1−t) + ε − (t/d) ε²/(t²+ε),
  0 ≤ ε ≤ U(t,d) := min{ β₀ s², d(s−d) + β₀ d²(s−d)²/(d² + β₀(s−d)²) }.
**Lemma C (certified).** sup Φ over this domain ≤ β₀ = 2991/10000.
Proof: exact-rational branch and bound (sc/cert.py, Python Fractions, no floating point in any
inequality that is used; floats only to pick a rational tangent point). On a box [t0,t1]×[d0,d1]:
t(1−t) ≤ T̄; k := t/d ≥ max(1, t0/d1); t² ≤ t1²; U ≤ Ū (termwise monotone bounds); ψ(ε) = ε − kε²/(c+ε)
is decreasing in k, increasing in c, concave in ε ≥ 0, so max over [0,Ū] ≤ ψ(ε0) + max(ψ'(ε0)(0−ε0), ψ'(ε0)(Ū−ε0))
for any rational ε0 ∈ [0,Ū]. Bisection closes all boxes: β₀ = 2991/10000 needs 39,977 boxes (depth 26);
3/10 needs ~1,400 boxes. Empty-box test: discard only if d0 > t1 or d0 ≥ 1 − t0 (closed boxes
then cover the closed domain {0 ≤ d ≤ t, d ≤ 1−t}, 0 ≤ t ≤ 1).
Independent check (sc/cert2.py): generic outward-rounded (nextafter) interval arithmetic, 3-D boxes
in (t, d, λ) with ε = λ·U(t,d), λ ∈ [0,1] (so ε ∈ [0,U] is covered exactly), round-robin splitting,
penalty lower bound from interval lower ends only. Certifies β₀ = 2991/10000 with 18,919,569 boxes
(depth 46); 3/10 with 595,561 boxes. (Numerically the true sup with the β₀-cap ≈ 0.299060 at
t ≈ 0.4295, d ≈ 0.3627, ε ≈ 0.0871; the self-consistent fixed point of this one-step method is ≈ 0.299054.)
Hence |E(H)| ≤ β₀σ². ∎

## Adversarial self-check (round 1)
- f_y ≤ Δ_F: f_y = deg_F(y) by definition, Δ_F = Δ(F). ✓
- Direction of S-substitution: coefficient of S in the bound is +Δ/Δ_F > 0 → upper bound on S is correct. ✓
- E − S ≥ 0 needed? Not needed for validity of (4) (we substitute an upper bound on S into an expression
  increasing in S), but true anyway. ✓
- Case Δ_F large (= Δ): reduces exactly to KMP (k = 1) with the E-cap Γ; the gain comes from d < t region. ✓
- Is d ≤ t used? Only via k ≥ 1; certificate uses k ≥ max(1,t0/d1), valid since d ≤ t. ✓
- Domain: certificate covers all t ∈ (0,1), d ∈ (0, min(t,1−t)); boxes with d0 ≥ min(t1,1−t0) are empty. ✓
- Induction: hypothesis used on F (in Step 3: only through F' ⊊ F, plus E ≤ β₀(σ−Δ)²). ✓
- Open risk: none found yet; Neon review pending. Literature: no improvement of KMP's β found
  (arXiv listing/websearch Dec 5 2026); KMP v1 only.

## Adversarial self-check (round 2, strict)
- Other uses of Δ in KMP Lemma 2.2 are untouched: (2.2) |E_H(C)| ≤ Δ|C| (H-degrees of C), (2.3)
  Σ_A deg_G a ≤ Δ(σ − deg v), (2.6) Σ h_x ≤ Δ², and h_x + f_x ≤ deg_H x ≤ Δ all still use Δ = Δ(H),
  correctly. Only f_x, f_y in the (2.4) summation are replaced by Δ(F) ≤ Δ(H). ✓
- F inherits KMP's hypotheses: bipartite (subgraph of H); E(F) pairwise within distance 2 in L(G)
  and, since the witnessing G-edge joins endpoints of the two edges, also in L(G[V(F)]) ✓; σ for F
  is computed from G[V(F)]-degrees (NOT F-degrees), and σ_{G[V(F)]}(F) ≤ σ_{G[B]}(F) ≤ σ − Δ ✓.
  Inside KMP's step applied to F, the subgraph F' = F[B'] and host G[V(F)][B'] = G[B'] ✓.
- Edge cases: Δ(F) = 0 ⇔ E = 0 (handled before dividing by Δ_F); E = 1 handled; σ small: m ≥ 2,
  E ≥ 1 forces σ ≥ Δ + 2; t ≥ 1/2 allowed (then d < 1 − t ≤ 1/2). Non-integer optimisers are
  irrelevant: Lemma C is proved over the real relaxation, which contains every integer instance.
- Monotonicity of the final bound in S (coefficient +Δ/Δ_F) and of Γ in s (both terms increasing
  in s − Δ_F) re-verified. ✓

## Novelty check (2026-12-05)
- KMP arXiv:2607.02698 has only v1 (2 Jul 2026). arXiv search (abstracts: "strong clique",
  "Ore-degree", "strong chromatic index", sorted by date) finds no improvement of KMP's β.
- Lu–Qiao–Ying–Song arXiv:2611.38638 (claimed proof of ω(L(G)²) ≤ Δ² + ⌊Δ/2⌋²) works with
  densities normalised by the maximum degree D; it does not state an Ore-degree bound and a Δ-bound
  cannot imply one (e.g. K_{a,b} with b ≪ a: 5/4·a² is not ≤ β(a+b)² for β < 5/4). They use KMP's
  Ore recurrence only numerically for small finite cases.
- 2612.02357 (random star forests): χ'_s ≤ 0.33332 θ² for large Ore-degree θ — colouring bound,
  larger than our clique bound, not comparable as a statement about cliques.
- Davey et al. 2607.17421 / 2611.22031: strong chromatic index bounds (1.73, 1.6388 Δ²); not Ore.

## Optimisation: two-step functional induction ⇒ β ≤ 2982/10000 (two independent certificates)
Let u = Δ(H)/σ_G(H). F0(u) := min(β₀, g(u)), g(u) = u(1−u) + β₀u²(1−u)²/(u² + β₀(1−u)²), is a valid bound
|E(H)| ≤ F0(u)σ² for EVERY bipartite strong clique: β₀ by the Theorem; g by KMP's one-step argument with the
Theorem applied to F' (for |E(H)| = 1: u = 1/σ ≤ 1/2 and |E|/σ² = u² ≤ u(1−u) ≤ g(u)).
Define the operator T[F](t) := sup{ Φ(t,d,ε) : 0 < d ≤ t, d < 1−t, 0 ≤ ε ≤ sup_{d<r≤1−t} F(d/r) r² } ∨ t(1−t).
If F is valid for all bipartite strong cliques then so is min(F, T[F]): this is Steps 1–2 above with Step 3
replaced by "|E(F)| ≤ F(Δ_F/σ_F)σ_F², r = σ_F/σ ∈ (d, 1−t]". No fixed-point argument is needed; each
iterate is unconditionally valid.
- F1 := min(F0, T[F0]) as a step function on 2048 u-cells (upper bounds per closed cell from a best-first
  exact-rational B&B; note sup_r F0(d/r)r² = min(β₀s², Γ(d,s)) by monotonicity in r).
- Check sup_t T[F1](t) ≤ 2982/10000 by exact-rational B&B in (t, d, r) (cap ≤ max F1 over the cells meeting
  [d0/r1, d1/r0], times r1²): CERTIFIED, 54,465 boxes (sc/iter2.py, log sc/iter2_2982.log, ~105 s).
- Consequences: general strong cliques |E(H)| ≤ (1.2982/4)σ² = 0.32455σ²; ω(L(G)²) ≤ 1.2982Δ².
- Independent second checker (sc/iter2_check2.py): IEEE floats with outward rounding (nextafter),
  closed-form ψ-maximum (max_{ε≥0} ψ = c(√k − √(k−1))², attained at ε* = c(√(k/(k−1)) − 1); ψ(U) used when
  U ≤ ε*), different F1 grid (1024 cells, depth-first guess-and-verify), stage-2 split order t → r → d
  round-robin. CERTIFIED 2982/10000: 124,301 boxes (log sc/check2_2982.log). Both checkers agree.
- STATUS: β ≤ 2982/10000 double-certified (still not peer reviewed).

## Is this the limit of the method?
- One-step (constant-β) induction: fixed point ≈ 0.299054 (so 2991/10000 is essentially optimal for it).
- Functional induction (iterating T): numerics converge to ≈ 0.298044 (t* ≈ 0.431); iterate values
  0.29906, 0.29814, 0.29805, 0.298044, … (sc/opt2.py). So ≈ 0.2980 is the limit of this recursion.
- Extra cap S ≤ Δ·Δ(F)/Δ (from f_x ≤ Δ(F)) gives no gain (sc/opt1.py).
- Going further needs a new structural inequality (e.g. a better |E_H(C)| bound; Neon's estimate: even
  |E_H(C)| = 0 gains only ~5e-4 in the KMP frame).

## NEW-1: a second structural inequality (breaks the ≈0.2980 limit of the recursion above)
(Idea surfaced in the AI brainstorm neon/STRUCT3.md §(d); re-derived here.)
Let h := Σ_{x∈B_X} h_x = |E_H(A, B_X)|. The edges counted by h, the Π edges, and the Δ edges av are pairwise
distinct G-edges incident to A, so
  h + Π + Δ ≤ Σ_{a∈A} deg_G a ≤ Δ(σ − deg_G v) ≤ Δ(σ − Δ) =: 𝒜.            (5)
(KMP only used h ≤ Δ².) In Step 2 use the AM-GM weights p = E/(h+E), q = h/(h+E):
S ≤ p²h + q²E = hE/(h+E), hence by (2): Π ≥ k(E − S) ≥ kE²/(h+E), k := Δ/Δ_F ≥ 1.
With h ≤ min(Δ², 𝒜 − Π) (from (5)) and |E(H)| ≤ 𝒜 + E − Π (from (1)), put w := 𝒜 + E − Π. Then
𝒜 − Π + E = w, so Π(h+E) ≥ kE² gives (𝒜+E−w)·w ≥ kE², i.e. w² − (𝒜+E)w + kE² ≤ 0. Therefore
  |E(H)| ≤ min{ 𝒜 + E − kE²/(Δ²+E),  w₊ },  w₊ = ((𝒜+E) + √((𝒜+E)² − 4kE²))/2,             (6)
and if (𝒜+E)² < 4kE² the configuration is impossible. (E = 0: bound 𝒜 ≤ σ²/4.)
Recursion with (6) in place of (4) (same Step 3 / functional caps): numerical limit ≈ 0.297283
(sc/opt3.py; iterates from F0 = min(0.2982, g): 0.2982, 0.297354, 0.297286, 0.2972834, …).
Certification: two independent checkers, sc/iter3_float.py (outward-rounded floats) and
sc/iter3_exact.py (exact rationals, sqrt-free root test: v ≥ w₊ ⇔ v ≥ (𝒜+E)/2 ∧ v² − (𝒜+E)v + kE² ≥ 0).
Pilots: both certify 2980/10000. Main runs, two-stage (F0 = min(2982/10000, g_{2982/10000}) valid by the
previous section; F1 = min(F0, T₆[F0]) step function; check sup T₆[F1] ≤ target):
- iter3_exact.py 2975/10000, NC=768: CERTIFIED (stage 2: 22,329 boxes; log sc/iter3x_2975.log).
- iter3_float.py 2975/10000, NC=1024: CERTIFIED (stage 2: 29,701 boxes; log sc/iter3_2975.log).
⇒ β ≤ 2975/10000 = 119/400 (double-certified, NOT yet reviewed by an independent reader; the AI review
of NEW-1 is pending because the agy slot is reserved for another worker).
Consequences: general strong cliques |E(H)| ≤ (1.2975/4)σ² = 0.324375σ²; ω(L(G)²) ≤ 1.2975Δ².
Numerical limit of the NEW-1 recursion ≈ 0.297283 (a third iterate would give ≈ 0.29729).

### NEW-1 adversarial self-check (strict)
- Distinctness in (5): h counts H-edges a–x with x ∈ B_X; Π counts G-edges a–y (y ∈ B_Y) and non-H G-edges a–x
  (x ∈ B_X): disjoint by B_X ∩ B_Y = ∅ and by "∖E(H)". The Δ edges va have v ∉ B (B = V ∖ N_G[v]), so they
  are in neither. All are G-edges with exactly one end in A counted once from that end. ✓
- v ∉ A (A = N_H(v), loopless). Budget: each a ∈ A has va ∈ E(H), so deg_G a ≤ σ − deg_G v; summing,
  Σ_A deg_G a ≤ Δ(σ − deg_G v) ≤ Δ(σ − Δ) since deg_G v ≥ deg_H v = Δ. (Degrees are in the reduced host
  G[V(H)], as is σ, consistently with KMP's WLOG.) ✓
- (1) and (5) are two separate consequences of the same budget, used as two separate valid inequalities
  (no double use): |E(H)| ≤ (Σ_A deg − Π) + Δ(deg v − Δ) + E ≤ 𝒜 − Π + E and h ≤ Σ_A deg − Π − Δ ≤ 𝒜 − Π. ✓
- Quadratic direction: w_true := 𝒜 + E − Π ≥ |E(H)|, and w_true ≥ h + E > 0 (E ≥ 1), so Π ≥ kE²/(h+E) ≥ kE²/w_true,
  i.e. q(w_true) = w_true² − (𝒜+E)w_true + kE² ≤ 0; hence w_true lies between the real roots and
  |E(H)| ≤ w_true ≤ w₊ (the larger root). q(w_true) ≤ 0 also forces disc ≥ 0. ✓
- Checker test: for k ≥ klo, 𝒜 ≤ Ahi, ε ∈ [e0,e1] and v ≥ 0: q_true(v) ≥ v² − (Ahi+e1)v + klo·e0², and
  v ≥ (Ahi+e1)/2 ≥ vertex; so the test certifies v ≥ w₊ (or no root ⇒ infeasible). ✓
- Brute force (theory/bf/bf_new1.py, exact Fractions): random G (n ≤ 24) with random 2-colourings and greedy
  maximal bipartite strong cliques, plus C5 blow-ups with random extra edges; for EVERY max-degree root v the
  script asserts: v ∉ A, the budget, distinctness h+Π+Δ ≤ Σ_A deg, (5), (1), Step 1, (2), AM-GM with total h,
  Π(h+E) ≥ kE², q(w_true) ≤ 0, disc ≥ 0, |E(H)| ≤ min(b1, w₊). 22,359 (instance, root) audits with E(F) > 0
  (seeds 1, 7, 11, 12, 13): NO VIOLATION (max |E(H)|/w₊ = 0.877).

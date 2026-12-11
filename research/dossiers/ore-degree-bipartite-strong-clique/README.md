# Ore-degree bound for bipartite strong cliques: β ≤ 2975/10000 (DRAFT, not peer reviewed)

**Claim.** If H ⊆ G is bipartite and E(H) is a clique in L(G)², then |E(H)| ≤ (2975/10000)·σ_G(H)²,
where σ_G(H) = max_{xy∈E(H)} deg_G x + deg_G y. Previous best: 620/1987 ≈ 0.31203 (Kumar–Mohar–Pragada,
arXiv:2607.02698); Faron–Postle conjecture 1/4. Via the Faron–Postle reduction: any strong clique has
|E(H)| ≤ 0.324375·σ_G(H)² (was 2607/7948 ≈ 0.32801), hence ω(L(G)²) ≤ 1.2975·Δ². (The first, simpler step gives 2991/10000; see below.)

**Credit.** The proof is Kumar–Mohar–Pragada's Lemma 2.2 argument with one inequality sharpened
(f_x, f_y ≤ Δ(F) rather than Δ(H)) and |E(F)| bounded by their own one-step bound applied to F. The
resulting 3-variable real inequality is certified by two independent computer checks. See NOTE.md
for the full proof, both adversarial passes, and the novelty check.

**Context / caveat.** Lu–Qiao–Ying–Song (arXiv:2611.38638, Nov 2026) claim ω(L(G)²) ≤ Δ² + ⌊Δ/2⌋²;
if correct, our Δ-form corollary is superseded. The Ore-degree statements are not implied by any
Δ-bound, so the β improvement is the content of this dossier.

**Reproduce** (Python 3, stdlib only):
- `python3 certificates/cert.py 2991/10000`  — exact rationals, ~2 s, 39,977 boxes
- `python3 certificates/cert2.py 2991/10000` — independent interval arithmetic, ~3 min, 18.9M boxes
- `certificates/num1.py` — numerical (non-rigorous) location of the sup (needs numpy)

**Optimisation (two independent certificates agree):** two-step functional induction gives
β ≤ 2982/10000 (`python3 certificates/iter2.py 2982/10000 2048`, exact rationals, ~2 min; independent
`python3 certificates/iter2_check2.py 2982/10000 1024`, outward-rounded floats, ~10 min). Consequences:
|E(H)| ≤ (12982/40000)σ² for all strong cliques, ω(L(G)²) ≤ 1.2982Δ². The limit of this recursion is ≈ 0.29804
(numerics, `certificates/opt2.py`).

**NEW-1 (second structural inequality; two independent certificates agree; brute-force audit `certificates/bf_new1.py` finds no violation; independent AI review AI_ADVERSARIAL_REVIEW_NEW1.md: SURVIVES; not peer reviewed):**
|E_H(A,B_X)| + Π + Δ ≤ Δ(σ−Δ) turns KMP's linear Π-bound into a quadratic constraint (NOTE.md, "NEW-1"),
breaking the ≈0.2980 limit of the first recursion: β ≤ 2975/10000
(`certificates/iter3_exact.py 2975/10000 768`, exact rationals; `certificates/iter3_float.py 2975/10000 1024`,
outward-rounded floats; stage-1 cell values are checkpointed in the .ckpt files). Consequences:
|E(H)| ≤ 0.324375σ² for all strong cliques, ω(L(G)²) ≤ 1.2975Δ². Limit of this recursion ≈ 0.29728.

Lean: LEAN_STATEMENTS.md, LEAN_PLAN.md (kernel-checked box cover via `decide +kernel`, no native_decide), LEAN_SKELETON.md — text only, not compiled. AI_ADVERSARIAL_REVIEW.md: independent AI review
asked to break the proof (verdict SURVIVES; its notes are folded into NOTE.md).

**Paper draft (internal review only, not for submission):** `paper/ore_beta.tex` (self-contained LaTeX write-up of the
2975/10000 theorem, NEW-1, certificate method, credit, limitations; not compiled on the authoring machine — no TeX installed).

**Uncertified lead (not part of any claim):** `leads/LEADS_ANALYSIS.md`. The two leads (pair overlap in B_Y, second root in F)
are dead ends as local inequalities. A C-side cover constraint (H-edges at C = N_G(v)∖A force a cover of E_H(A,B_X) ∪ E(F)
of size ≥ (|E_H(A,B_X)|+|E(F)|)/Δ inside a set of size ≤ σ) does bind at the extremum, but a heuristic numerical model
(`leads/cside/*.py`, numpy random search, NOT rigorous) suggests only β ≈ 0.296. Not certified, not pursued.

Status: draft for internal review. Do not merge.

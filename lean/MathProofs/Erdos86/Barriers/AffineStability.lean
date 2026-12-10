import MathProofs.Erdos86.Barriers.TransitiveExact
import MathProofs.Erdos86.Barriers.TournamentRank
import MathProofs.Erdos86.Barriers.TournamentCounting
import MathProofs.Erdos86.Barriers.AffineCounting

/-!
# PROOF.md Theorem 1: stability of affine odd-square seeds

`affine_stability : Theorem1` proves the `Statements.lean` proposition as stated there. Let `a` be
a tournament matrix over `F₂`, `b` arbitrary, `S = S(a, b)` the affine seed, and `G ⊆ Q_n`
square-free. Write `m = 2^{n-1}`, `R = |S \ G|`, `O_i = {j : a_{ij} = 1}`, `d_i = |O_i|` and
`f_j(x) = b_j + Σ_{k ∈ x} a_{jk}`. Then `ρ(G) ≤ 1/2 − δ + 67/n + √(32 δ)` with `δ = R/(nm)`.

The proof follows PROOF.md's decomposition of the added edges `G \ S` into easy and hard ones.
Two steps take a different route; the bound proved is the stated one.

* Blocking (`blocked_square_seed`): let `(i, x)` be a non-seed edge and `j ∈ O_i` with
  `f_j(x) = 1` (`j ∈ blockers a b (i, x)`). Then the other three edges of the `(i, j)`-square
  through `(i, x)` are seed edges. If `(i, x) ∈ G`, one of them is deleted
  (`blocked_square_not_full`).
* Charging (`sum_card_blockers_le`): `Σ_{e ∈ G \ S} k(e) ≤ (n − 1) R`, where `k(e)` is the number
  of blockers of `e`. A blocking pair is coded by a deleted seed edge of its square together with
  the other direction of the square. The code is injective because a blocked square has exactly
  one non-seed edge (`eq_of_squareOf_eq`).
* Easy edges (`card_easy_le`): call `(i, x)` easy when `16 k(i, x) ≤ d_i`. At most `16 · 2^n`
  edges of `Q_n` are easy. In one direction, easy edges are the vertices where the affine map
  `x ↦ (f_j(x))_{j ∈ O_i}` has small weight. Its rank is at least `(d_i − 1)/2` by
  `TournamentRank`, so `AffineCounting` gives
  `#easy_i · 16^{d_i} ≤ 15^{d_i} · 2^n` (`card_easy_dir_mul_le`). Summing with the Kraft-type
  inequality `Σ_i 15^{d_i} 16^{n−1−d_i} ≤ 16^n` (`TournamentCounting`) replaces PROOF.md's
  sorted-outdegree geometric series.
* Hard edges (`card_hard_sq_le`): a hard addition `e` in direction `i` has `2 d_i + 1 ≤ 32 k(e)`.
  The quadratic mass bound `(Σ_i A_i)^2 ≤ m Σ_i (2 d_i + 1) A_i` of `TournamentCounting`, with
  charging, gives `|H|^2 ≤ 32 m (n − 1) R`. This replaces PROOF.md's sorted filling argument
  (`X < 2 + √(32 R (n − 1)/m)`).
* Seed size (`two_mul_card_affineSeed_le`): `2 |S| ≤ (n + 1) m`, since at most one direction has
  no out-neighbour.
* Assembly (`stability_arith`): `|G| = |S| − R + |easy| + |H|`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset
open scoped Matrix

namespace AffineStability

open TransitiveExact TournamentCounting TournamentRank AffineCounting

variable {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}

/-! ### Blocking directions -/

/-- The directions `j ∈ O_i` with `f_j(x) = 1`. For a non-seed edge `e = (i, x)`, each of them
spans with `e` a square whose other three edges are seed edges. -/
def blockers (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (e : Fin n × Finset (Fin n)) :
    Finset (Fin n) :=
  (outNbrs a e.1).filter fun j => b j + linForm (a j) e.2 = 1

/-- An edge `(i, x)` is easy when at most `d_i / 16` directions block it. -/
def IsEasy (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (e : Fin n × Finset (Fin n)) :
    Prop :=
  16 * (blockers a b e).card ≤ (outNbrs a e.1).card

instance (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) : DecidablePred (IsEasy a b) :=
  fun e => by unfold IsEasy; infer_instance

/-- `f_j` ignores bit `j`, because `a_{jj} = 0`. -/
theorem linForm_erase_self (ha : IsTournament a) (j : Fin n) (x : Finset (Fin n)) :
    linForm (a j) (x.erase j) = linForm (a j) x := by
  by_cases hj : j ∈ x
  · have h := linForm_insert (a j) (notMem_erase j x)
    rw [insert_erase hj, ha.1 j, add_zero] at h
    exact h.symm
  · rw [erase_eq_of_notMem hj]

/-- For `j ∈ O_i`, `f_j` ignores bit `i`, because `a_{ji} = 0`. -/
theorem linForm_flip_of_mem (ha : IsTournament a) {i j : Fin n} (hj : j ∈ outNbrs a i)
    (x : Finset (Fin n)) : linForm (a j) (flipCoord i x) = linForm (a j) x := by
  rw [linForm_flip, eq_zero_of_eq_one ha (mem_outNbrs.1 hj), add_zero]

/-- The blockers of `(i, x)` do not depend on bit `i`. -/
theorem blockers_flip (ha : IsTournament a) (i : Fin n) (x : Finset (Fin n)) :
    blockers a b (i, flipCoord i x) = blockers a b (i, x) := by
  ext j
  simp only [blockers, mem_filter]
  constructor
  · rintro ⟨hj, h⟩
    exact ⟨hj, by rwa [linForm_flip_of_mem ha hj] at h⟩
  · rintro ⟨hj, h⟩
    exact ⟨hj, by rwa [linForm_flip_of_mem ha hj]⟩

/-- **Blocking.** Let `(i, x)` be a non-seed edge and `j` a blocker of it. The other three edges
of the `(i, j)`-square through `(i, x)` are seed edges: the opposite `i`-edge `(i, x △ {j})` and
the two `j`-edges `(j, x \ {j})` and `(j, (x \ {j}) ∪ {i})`. -/
theorem blocked_square_seed (ha : IsTournament a) {i j : Fin n} {x : Finset (Fin n)}
    (hix : i ∉ x) (hns : (i, x) ∉ affineSeed a b) (hj : j ∈ blockers a b (i, x)) :
    (i, flipCoord j x) ∈ affineSeed a b ∧ (j, x.erase j) ∈ affineSeed a b ∧
      (j, insert i (x.erase j)) ∈ affineSeed a b := by
  rw [blockers, mem_filter] at hj
  obtain ⟨hjO, hfj⟩ := hj
  have hij := mem_outNbrs.1 hjO
  have hne : i ≠ j := ne_of_eq_one ha hij
  have hji : a j i = 0 := eq_zero_of_eq_one ha hij
  have hfi : b i + linForm (a i) x = 0 := by
    rw [mem_affineSeed] at hns
    exact zmod2_eq_zero_of_ne_one fun h => hns ⟨hix, h⟩
  have hiz : i ∉ x.erase j := fun h => hix (mem_of_mem_erase h)
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_affineSeed]
    refine ⟨by rw [mem_flip_of_ne hne]; exact hix, ?_⟩
    rw [linForm_flip, hij, ← add_assoc, hfi, zero_add]
  · rw [mem_affineSeed]
    exact ⟨notMem_erase j x, by rw [linForm_erase_self ha]; exact hfj⟩
  · rw [mem_affineSeed]
    refine ⟨?_, ?_⟩
    · rw [mem_insert]
      rintro (h | h)
      · exact hne h.symm
      · exact notMem_erase j x h
    · rw [linForm_insert (a j) hiz, hji, add_zero, linForm_erase_self ha]
      exact hfj

/-- In a square-free `G`, an edge `(i, x) ∈ G` and a direction `j ≠ i` leave one of the other
three edges of their square outside `G`. -/
theorem blocked_square_not_full {G : Finset (Fin n × Finset (Fin n))} (hsf : SquareFree G)
    {i j : Fin n} {x : Finset (Fin n)} (hne : i ≠ j) (hix : i ∉ x) (he : (i, x) ∈ G) :
    ¬ ((i, flipCoord j x) ∈ G ∧ (j, x.erase j) ∈ G ∧ (j, insert i (x.erase j)) ∈ G) := by
  rintro ⟨h1, h2, h3⟩
  have hiz : i ∉ x.erase j := fun h => hix (mem_of_mem_erase h)
  apply hsf i j (x.erase j) hne hiz (notMem_erase j x)
  by_cases hjx : j ∈ x
  · have hf : flipCoord j x = x.erase j := by simp [flipCoord, hjx]
    rw [hf] at h1
    refine ⟨h1, h2, h3, ?_⟩
    rw [insert_erase hjx]
    exact he
  · have hx : x.erase j = x := erase_eq_of_notMem hjx
    have hf : flipCoord j x = insert j x := by simp [flipCoord, hjx]
    rw [hf] at h1
    rw [hx] at h2 h3 ⊢
    exact ⟨he, h2, h3, h1⟩

/-! ### Charging blocked squares to deleted seed edges -/

/-- The blocking pairs `⟨e, j⟩`: `e ∈ G \ S(a, b)` and `j` blocks `e`. -/
def blockPairs (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2)
    (G : Finset (Fin n × Finset (Fin n))) : Finset (Σ _ : Fin n × Finset (Fin n), Fin n) :=
  (G \ affineSeed a b).sigma fun e => blockers a b e

/-- The deleted seed edges `d ∈ S(a, b) \ G`, each with one of its `n − 1` other directions. -/
def deletedSquares (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2)
    (G : Finset (Fin n × Finset (Fin n))) : Finset (Σ _ : Fin n × Finset (Fin n), Fin n) :=
  (affineSeed a b \ G).sigma fun d => univ.erase d.1

/-- The code of a blocking pair `⟨(i, x), j⟩`: a seed edge of its square that is missing from
`G`, with the other direction of the square. -/
def chargeCode (G : Finset (Fin n × Finset (Fin n))) (p : Σ _ : Fin n × Finset (Fin n), Fin n) :
    Σ _ : Fin n × Finset (Fin n), Fin n :=
  if (p.1.1, flipCoord p.2 p.1.2) ∉ G then ⟨(p.1.1, flipCoord p.2 p.1.2), p.2⟩
  else if (p.2, p.1.2.erase p.2) ∉ G then ⟨(p.2, p.1.2.erase p.2), p.1.1⟩
  else ⟨(p.2, insert p.1.1 (p.1.2.erase p.2)), p.1.1⟩

/-- The square spanned by the edge `p.1` and the direction `p.2`: its two directions and its
lower corner. -/
def squareOf (p : Σ _ : Fin n × Finset (Fin n), Fin n) : Finset (Fin n) × Finset (Fin n) :=
  ({p.1.1, p.2}, p.1.2.erase p.2)

/-- Two vertices with the same trace off `j` are equal or differ in bit `j`. -/
theorem eq_or_eq_flip_of_erase_eq {j : Fin n} {x x' : Finset (Fin n)}
    (h : x.erase j = x'.erase j) : x' = x ∨ x' = flipCoord j x := by
  by_cases hj : j ∈ x <;> by_cases hj' : j ∈ x'
  · left
    calc x' = insert j (x'.erase j) := (insert_erase hj').symm
      _ = insert j (x.erase j) := by rw [h]
      _ = x := insert_erase hj
  · right
    calc x' = x'.erase j := (erase_eq_of_notMem hj').symm
      _ = x.erase j := h.symm
      _ = flipCoord j x := by simp [flipCoord, hj]
  · right
    calc x' = insert j (x'.erase j) := (insert_erase hj').symm
      _ = insert j (x.erase j) := by rw [h]
      _ = insert j x := by rw [erase_eq_of_notMem hj]
      _ = flipCoord j x := by simp [flipCoord, hj]
  · left
    calc x' = x'.erase j := (erase_eq_of_notMem hj').symm
      _ = x.erase j := h.symm
      _ = x := erase_eq_of_notMem hj

/-- A vertex whose trace off `i` is `z` is `z` or `z ∪ {i}`. -/
theorem eq_or_eq_insert_of_erase_eq {i : Fin n} {x' z : Finset (Fin n)} (h : x'.erase i = z) :
    x' = z ∨ x' = insert i z := by
  by_cases hi : i ∈ x'
  · right
    rw [← h, insert_erase hi]
  · left
    rw [← h, erase_eq_of_notMem hi]

/-- The code of a blocking pair is a deleted seed edge with another direction, and it spans the
same square. -/
theorem chargeCode_spec (ha : IsTournament a) {G : Finset (Fin n × Finset (Fin n))}
    (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) {p : Σ _ : Fin n × Finset (Fin n), Fin n}
    (hp : p ∈ blockPairs a b G) :
    chargeCode G p ∈ deletedSquares a b G ∧ squareOf (chargeCode G p) = squareOf p := by
  obtain ⟨⟨i, x⟩, j⟩ := p
  rw [blockPairs, mem_sigma, mem_sdiff] at hp
  obtain ⟨⟨heG, heS⟩, hj⟩ := hp
  have hix : i ∉ x := mem_cubeEdges.1 (hG heG)
  have hne : i ≠ j := ne_of_eq_one ha (mem_outNbrs.1 (mem_filter.1 hj).1)
  obtain ⟨hs1, hs2, hs3⟩ := blocked_square_seed ha hix heS hj
  have hnf := blocked_square_not_full hsf hne hix heG
  have hiz : i ∉ x.erase j := fun h => hix (mem_of_mem_erase h)
  by_cases h1 : (i, flipCoord j x) ∈ G
  · by_cases h2 : (j, x.erase j) ∈ G
    · have h3 : (j, insert i (x.erase j)) ∉ G := fun h3 => hnf ⟨h1, h2, h3⟩
      have hc : chargeCode G ⟨(i, x), j⟩ = ⟨(j, insert i (x.erase j)), i⟩ := by
        simp [chargeCode, h1, h2]
      rw [hc, deletedSquares, mem_sigma, mem_sdiff, mem_erase]
      refine ⟨⟨⟨hs3, h3⟩, hne, mem_univ _⟩, ?_⟩
      simp only [squareOf, Prod.mk.injEq]
      exact ⟨pair_comm j i, erase_insert hiz⟩
    · have hc : chargeCode G ⟨(i, x), j⟩ = ⟨(j, x.erase j), i⟩ := by
        simp [chargeCode, h1, h2]
      rw [hc, deletedSquares, mem_sigma, mem_sdiff, mem_erase]
      refine ⟨⟨⟨hs2, h2⟩, hne, mem_univ _⟩, ?_⟩
      simp only [squareOf, Prod.mk.injEq]
      exact ⟨pair_comm j i, erase_eq_of_notMem hiz⟩
  · have hc : chargeCode G ⟨(i, x), j⟩ = ⟨(i, flipCoord j x), j⟩ := by
      simp [chargeCode, h1]
    rw [hc, deletedSquares, mem_sigma, mem_sdiff, mem_erase]
    refine ⟨⟨⟨hs1, h1⟩, hne.symm, mem_univ _⟩, ?_⟩
    simp only [squareOf, Prod.mk.injEq]
    exact ⟨trivial, erase_flip_self j x⟩

/-- A blocked square has exactly one non-seed edge, so it determines its blocking pair. -/
theorem eq_of_squareOf_eq (ha : IsTournament a) {G : Finset (Fin n × Finset (Fin n))}
    (hG : G ⊆ cubeEdges n) {p p' : Σ _ : Fin n × Finset (Fin n), Fin n}
    (hp : p ∈ blockPairs a b G) (hp' : p' ∈ blockPairs a b G) (h : squareOf p = squareOf p') :
    p = p' := by
  obtain ⟨⟨i, x⟩, j⟩ := p
  obtain ⟨⟨i', x'⟩, j'⟩ := p'
  rw [blockPairs, mem_sigma, mem_sdiff] at hp hp'
  obtain ⟨⟨heG, heS⟩, hj⟩ := hp
  obtain ⟨⟨-, heS'⟩, hj'⟩ := hp'
  have hix : i ∉ x := mem_cubeEdges.1 (hG heG)
  have hne' : i' ≠ j' := ne_of_eq_one ha (mem_outNbrs.1 (mem_filter.1 hj').1)
  obtain ⟨hs1, hs2, hs3⟩ := blocked_square_seed ha hix heS hj
  simp only [squareOf, Prod.mk.injEq] at h
  obtain ⟨hdir, hcorner⟩ := h
  have hi' : i' ∈ ({i, j} : Finset (Fin n)) := by
    rw [hdir]
    exact mem_insert_self _ _
  have hj'm : j' ∈ ({i, j} : Finset (Fin n)) := by
    rw [hdir]
    exact mem_insert_of_mem (mem_singleton_self _)
  rw [mem_insert, mem_singleton] at hi' hj'm
  rcases hi' with rfl | rfl
  · obtain rfl : j' = j := hj'm.resolve_left hne'.symm
    rcases eq_or_eq_flip_of_erase_eq hcorner with hx | hx
    · subst hx
      rfl
    · exact absurd (by rw [hx]; exact hs1) heS'
  · obtain rfl : j' = i := hj'm.resolve_right hne'.symm
    rcases eq_or_eq_insert_of_erase_eq hcorner.symm with hx | hx
    · exact absurd (by rw [hx]; exact hs2) heS'
    · exact absurd (by rw [hx]; exact hs3) heS'

/-- **Charging.** `Σ_{e ∈ G \ S} k(e) ≤ (n − 1) R`. -/
theorem sum_card_blockers_le (ha : IsTournament a) {G : Finset (Fin n × Finset (Fin n))}
    (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) :
    ∑ e ∈ G \ affineSeed a b, (blockers a b e).card ≤ (n - 1) * (affineSeed a b \ G).card := by
  have h1 : ∑ e ∈ G \ affineSeed a b, (blockers a b e).card = (blockPairs a b G).card := by
    rw [blockPairs, card_sigma]
  have h2 : (deletedSquares a b G).card = (n - 1) * (affineSeed a b \ G).card := by
    rw [deletedSquares, card_sigma]
    have h : ∀ d ∈ affineSeed a b \ G, (univ.erase d.1).card = n - 1 := fun d _ => by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]
  rw [h1, ← h2]
  refine card_le_card_of_injOn (chargeCode G) ?_ ?_
  · intro p hp
    exact mem_coe.2 (chargeCode_spec ha hG hsf (mem_coe.1 hp)).1
  · intro p hp p' hp' hpp'
    have hs := (chargeCode_spec ha hG hsf (mem_coe.1 hp)).2
    have hs' := (chargeCode_spec ha hG hsf (mem_coe.1 hp')).2
    exact eq_of_squareOf_eq ha hG (mem_coe.1 hp) (mem_coe.1 hp') (by rw [← hs, hpp', hs'])

/-! ### Easy edges -/

/-- The indicator vector of a vertex `x` of `Q_n` in `F₂^n`. -/
def indicator (x : Finset (Fin n)) : Fin n → ZMod 2 := fun k => if k ∈ x then 1 else 0

/-- The vertices of `Q_n` are the vectors of `F₂^n`. -/
def indicatorEquiv : Finset (Fin n) ≃ (Fin n → ZMod 2) where
  toFun := indicator
  invFun v := univ.filter fun k => v k = 1
  left_inv x := by
    ext k
    by_cases hk : k ∈ x <;> simp [indicator, hk]
  right_inv v := by
    funext k
    have hcases : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
    rcases hcases (v k) with h | h <;> simp [indicator, h]

/-- The coefficient matrix of `x ↦ (f_j(x))_{j ∈ O_i}`: rows `O_i`, columns all directions. -/
def blockMatrix (a : Fin n → Fin n → ZMod 2) (i : Fin n) : Matrix (outNbrs a i) (Fin n) (ZMod 2) :=
  Matrix.of fun j k => a j k

theorem blockMatrix_mulVec_indicator (a : Fin n → Fin n → ZMod 2) (i : Fin n)
    (x : Finset (Fin n)) (j : outNbrs a i) :
    (blockMatrix a i *ᵥ indicator x) j = linForm (a j) x := by
  simp only [Matrix.mulVec, dotProduct, blockMatrix, Matrix.of_apply, indicator, mul_ite, mul_one,
    mul_zero, linForm]
  rw [sum_ite_mem, univ_inter]

/-- Filtering the coordinates of a subtype is filtering the underlying set. -/
theorem card_univ_filter_coe (s : Finset (Fin n)) (q : Fin n → Prop) [DecidablePred q] :
    (univ.filter fun j : s => q j).card = (s.filter q).card := by
  refine card_bij (fun j _ => (j : Fin n)) ?_ ?_ ?_
  · intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨j.2, hj.2⟩
  · intro j _ j' _ h
    exact Subtype.ext h
  · intro k hk
    rw [mem_filter] at hk
    exact ⟨⟨k, hk.1⟩, mem_filter.2 ⟨mem_univ _, hk.2⟩, rfl⟩

/-- Easy edges in direction `i` are the vertices where the affine map `x ↦ (f_j(x))_{j ∈ O_i}` has
at most `d_i / 16` ones. -/
theorem card_easy_eq (b : Fin n → ZMod 2) (i : Fin n) :
    (univ.filter fun x : Finset (Fin n) => IsEasy a b (i, x)).card =
      (univ.filter fun v : Fin n → ZMod 2 =>
        16 * (univ.filter fun j => ((fun j : outNbrs a i => b j) + blockMatrix a i *ᵥ v) j = 1).card
          ≤ Fintype.card (outNbrs a i)).card := by
  refine card_equiv indicatorEquiv fun x => ?_
  simp only [mem_filter, mem_univ, true_and]
  have hfilt : (univ.filter fun j : outNbrs a i =>
      ((fun j : outNbrs a i => b j) + blockMatrix a i *ᵥ indicatorEquiv x) j = 1) =
      univ.filter fun j : outNbrs a i => b j + linForm (a j) x = 1 := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply]
    rw [show indicatorEquiv x = indicator x from rfl, blockMatrix_mulVec_indicator]
  rw [hfilt, card_univ_filter_coe (outNbrs a i) (fun j => b j + linForm (a j) x = 1),
    Fintype.card_coe]
  rfl

/-- Half of the easy edges in direction `i` have `i ∉ x`: flipping bit `i` preserves easiness. -/
theorem card_easy_halve (ha : IsTournament a) (b : Fin n → ZMod 2) (i : Fin n) :
    2 * (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b (i, x)).card =
      (univ.filter fun x : Finset (Fin n) => IsEasy a b (i, x)).card := by
  have heasy : ∀ x, IsEasy a b (i, flipCoord i x) ↔ IsEasy a b (i, x) := by
    intro x
    unfold IsEasy
    rw [blockers_flip ha]
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter fun x : Finset (Fin n) => IsEasy a b (i, x)) (fun x => i ∉ x)
  rw [filter_filter, filter_filter] at hsplit
  have h1 : (univ.filter fun x : Finset (Fin n) => IsEasy a b (i, x) ∧ i ∉ x) =
      univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b (i, x) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  have h2 : (univ.filter fun x : Finset (Fin n) => IsEasy a b (i, x) ∧ ¬ i ∉ x).card =
      (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b (i, x)).card := by
    refine card_nbij' (flipCoord i) (flipCoord i) ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_coe, mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [mem_flip_self]
        exact hx.2.2
      · rw [heasy]
        exact hx.2.1
    · intro x hx
      rw [mem_coe, mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [heasy]
        exact hx.2.2
      · rw [mem_flip_self]
        exact not_not.2 hx.2.1
    · intro x _
      exact flip_flip i x
    · intro x _
      exact flip_flip i x
  rw [h1, h2] at hsplit
  omega

/-- `17^d 16^{⌊d/16⌋} ≤ 2 · 15^d · 2^{⌊d/2⌋}`. -/
theorem pow_seventeen_le (d : ℕ) : 17 ^ d * 16 ^ (d / 16) ≤ 2 * 15 ^ d * 2 ^ (d / 2) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.lt_or_ge d 16 with hd | hd
    · interval_cases d <;> norm_num
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 16 := ⟨d - 16, by omega⟩
      have h := ih e (by omega)
      have h1 : (e + 16) / 16 = e / 16 + 1 := by omega
      have h2 : (e + 16) / 2 = e / 2 + 8 := by omega
      rw [h1, h2]
      calc 17 ^ (e + 16) * 16 ^ (e / 16 + 1)
          = (17 ^ e * 16 ^ (e / 16)) * (17 ^ 16 * 16) := by ring
        _ ≤ (2 * 15 ^ e * 2 ^ (e / 2)) * (15 ^ 16 * 2 ^ 8) := Nat.mul_le_mul h (by norm_num)
        _ = 2 * 15 ^ (e + 16) * 2 ^ (e / 2 + 8) := by ring

/-- **Easy edges in one direction.** `#{x ∌ i | (i, x) easy} · 16^{d_i} ≤ 15^{d_i} · 2^n`. -/
theorem card_easy_dir_mul_le (ha : IsTournament a) (b : Fin n → ZMod 2) (i : Fin n) :
    (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b (i, x)).card *
        16 ^ (outNbrs a i).card ≤ 15 ^ (outNbrs a i).card * 2 ^ n := by
  set d := (outNbrs a i).card with hd
  set E := (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b (i, x)).card with hE
  set r := (blockMatrix a i).rank with hr
  set W := (univ.filter fun w : outNbrs a i → ZMod 2 =>
    16 * (univ.filter fun j => w j = 1).card ≤ Fintype.card (outNbrs a i)).card with hW
  have hhalf : 2 * E = (univ.filter fun x : Finset (Fin n) => IsEasy a b (i, x)).card :=
    card_easy_halve ha b i
  have hfib : (univ.filter fun x : Finset (Fin n) => IsEasy a b (i, x)).card * 2 ^ r ≤
      W * 2 ^ n := by
    have h := card_filter_affine_mul_le (blockMatrix a i) (fun j : outNbrs a i => b j)
      (fun w => 16 * (univ.filter fun j => w j = 1).card ≤ Fintype.card (outNbrs a i))
    rw [Fintype.card_fin] at h
    rw [card_easy_eq b i]
    exact h
  have hrank : d - 1 ≤ 2 * r :=
    (induced_tournament_rank_ge a ha (outNbrs a i)).trans
      (Nat.mul_le_mul_left 2 (Matrix.rank_submatrix_le (blockMatrix a i) id Subtype.val))
  have hw : W * 16 ^ d ≤ 17 ^ d * 16 ^ (d / 16) := by
    have h := card_lowWeight_mul_le (κ := outNbrs a i) (t := 16) (by norm_num)
    rw [Fintype.card_coe] at h
    rw [hW]
    convert h using 3
    rw [Fintype.card_coe]
  have hr2 : d / 2 ≤ r := by omega
  have key : E * 16 ^ d * (2 * 2 ^ r) ≤ 15 ^ d * 2 ^ n * (2 * 2 ^ r) := by
    calc E * 16 ^ d * (2 * 2 ^ r)
        = (univ.filter fun x : Finset (Fin n) => IsEasy a b (i, x)).card * 2 ^ r * 16 ^ d := by
          rw [← hhalf]
          ring
      _ ≤ W * 2 ^ n * 16 ^ d := Nat.mul_le_mul_right _ hfib
      _ = W * 16 ^ d * 2 ^ n := by ring
      _ ≤ 17 ^ d * 16 ^ (d / 16) * 2 ^ n := Nat.mul_le_mul_right _ hw
      _ ≤ 2 * 15 ^ d * 2 ^ (d / 2) * 2 ^ n := Nat.mul_le_mul_right _ (pow_seventeen_le d)
      _ ≤ 2 * 15 ^ d * 2 ^ r * 2 ^ n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hr2))
      _ = 15 ^ d * 2 ^ n * (2 * 2 ^ r) := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- **Easy edges.** At most `16 · 2^n` edges of `Q_n` are easy. -/
theorem card_easy_le (ha : IsTournament a) (b : Fin n → ZMod 2) (hn : 0 < n) :
    ((cubeEdges n).filter (IsEasy a b)).card ≤ 16 * 2 ^ n := by
  have hdir : ∀ i, (univ.filter fun x : Finset (Fin n) =>
      (i, x) ∈ (cubeEdges n).filter (IsEasy a b)).card * 16 ^ (n - 1) ≤
      2 ^ n * (15 ^ (outNbrs a i).card * 16 ^ (n - 1 - (outNbrs a i).card)) := by
    intro i
    have hfilter : (univ.filter fun x : Finset (Fin n) =>
        (i, x) ∈ (cubeEdges n).filter (IsEasy a b)) =
        univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b (i, x) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_cubeEdges]
    rw [hfilter]
    have h1 := card_easy_dir_mul_le ha b i
    have hd := card_outNbrs_le ha i
    calc (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b (i, x)).card * 16 ^ (n - 1)
        = (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b (i, x)).card *
            16 ^ (outNbrs a i).card * 16 ^ (n - 1 - (outNbrs a i).card) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hd]
      _ ≤ 15 ^ (outNbrs a i).card * 2 ^ n * 16 ^ (n - 1 - (outNbrs a i).card) :=
          Nat.mul_le_mul_right _ h1
      _ = 2 ^ n * (15 ^ (outNbrs a i).card * 16 ^ (n - 1 - (outNbrs a i).card)) := by ring
  have hkraft : ∑ i, 15 ^ (outNbrs a i).card * 16 ^ (n - 1 - (outNbrs a i).card) ≤ 16 ^ n :=
    sum_pow_mul_pow_le ha 15
  have h16 : (16 : ℕ) ^ n = 16 * 16 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ((cubeEdges n).filter (IsEasy a b)).card * 16 ^ (n - 1) ≤
      16 * 2 ^ n * 16 ^ (n - 1) := by
    rw [card_eq_sum_dir, sum_mul]
    calc ∑ i, (univ.filter fun x : Finset (Fin n) =>
          (i, x) ∈ (cubeEdges n).filter (IsEasy a b)).card * 16 ^ (n - 1)
        ≤ ∑ i, 2 ^ n * (15 ^ (outNbrs a i).card * 16 ^ (n - 1 - (outNbrs a i).card)) :=
          sum_le_sum fun i _ => hdir i
      _ = 2 ^ n * ∑ i, 15 ^ (outNbrs a i).card * 16 ^ (n - 1 - (outNbrs a i).card) := by
          rw [mul_sum]
      _ ≤ 2 ^ n * 16 ^ n := Nat.mul_le_mul_left _ hkraft
      _ = 16 * 2 ^ n * 16 ^ (n - 1) := by rw [h16]; ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-! ### Hard edges -/

/-- **Hard additions.** The added edges that are not easy satisfy
`|H|^2 ≤ 2^{n-1} · 32 (n − 1) R`. -/
theorem card_hard_sq_le (ha : IsTournament a) {G : Finset (Fin n × Finset (Fin n))}
    (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) :
    ((G \ affineSeed a b).filter fun e => ¬ IsEasy a b e).card ^ 2 ≤
      2 ^ (n - 1) * (32 * ((n - 1) * (affineSeed a b \ G).card)) := by
  set H := (G \ affineSeed a b).filter fun e => ¬ IsEasy a b e with hH
  set A : Fin n → ℕ := fun i => (H.filter fun e => e.1 = i).card with hAdef
  have hA : ∀ i, A i ≤ 2 ^ (n - 1) := by
    intro i
    rw [← card_filter_not_mem i]
    refine card_le_card_of_injOn (fun e => e.2) ?_ ?_
    · intro e he
      rw [mem_coe, mem_filter] at he
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have heG : e ∈ G := (mem_sdiff.1 (mem_filter.1 he.1).1).1
      have h := mem_cubeEdges.1 (hG heG)
      rw [he.2] at h
      exact h
    · intro e he e' he' h
      rw [mem_coe, mem_filter] at he he'
      exact Prod.ext (he.2.trans he'.2.symm) h
  have hHsum : H.card = ∑ i, A i :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun e _ => mem_coe.2 (mem_univ _)
  have hweighted : ∑ i, (2 * (outNbrs a i).card + 1) * A i =
      ∑ e ∈ H, (2 * (outNbrs a e.1).card + 1) := by
    rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := univ) fun e _ => mem_univ _]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, smul_eq_mul, mul_comm]
  have hhard : ∀ e ∈ H, 2 * (outNbrs a e.1).card + 1 ≤ 32 * (blockers a b e).card := by
    intro e he
    have h := (mem_filter.1 he).2
    unfold IsEasy at h
    omega
  have hcharge := sum_card_blockers_le (b := b) ha hG hsf
  calc H.card ^ 2 = (∑ i, A i) ^ 2 := by rw [hHsum]
    _ ≤ 2 ^ (n - 1) * ∑ i, (2 * (outNbrs a i).card + 1) * A i := sq_sum_le ha A hA
    _ = 2 ^ (n - 1) * ∑ e ∈ H, (2 * (outNbrs a e.1).card + 1) := by rw [hweighted]
    _ ≤ 2 ^ (n - 1) * ∑ e ∈ H, 32 * (blockers a b e).card :=
        Nat.mul_le_mul_left _ (sum_le_sum hhard)
    _ ≤ 2 ^ (n - 1) * ∑ e ∈ G \ affineSeed a b, 32 * (blockers a b e).card :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
    _ = 2 ^ (n - 1) * (32 * ∑ e ∈ G \ affineSeed a b, (blockers a b e).card) := by
        rw [← mul_sum]
    _ ≤ 2 ^ (n - 1) * (32 * ((n - 1) * (affineSeed a b \ G).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcharge)

/-! ### The size of the seed -/

/-- A direction carries at most `2^{n-1}` seed edges. -/
theorem card_dir_seed_le (b : Fin n → ZMod 2) (i : Fin n) :
    (univ.filter fun x : Finset (Fin n) => (i, x) ∈ affineSeed a b).card ≤ 2 ^ (n - 1) := by
  rw [← card_filter_not_mem i]
  exact card_le_card fun x hx => by
    rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, (mem_affineSeed.1 hx.2).1⟩

/-- A direction with an out-neighbour `j` carries exactly `2^{n-2}` seed edges: flipping bit `j`
exchanges the seed and the non-seed edges of direction `i`. -/
theorem two_mul_card_dir_seed (b : Fin n → ZMod 2) {i j : Fin n} (hij : a i j = 1)
    (hne : i ≠ j) :
    2 * (univ.filter fun x : Finset (Fin n) => (i, x) ∈ affineSeed a b).card = 2 ^ (n - 1) := by
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter fun x : Finset (Fin n) => i ∉ x) (fun x => b i + linForm (a i) x = 1)
  rw [card_filter_not_mem] at hsplit
  have heq : ((univ.filter fun x : Finset (Fin n) => i ∉ x).filter
        fun x => b i + linForm (a i) x = 1).card =
      ((univ.filter fun x : Finset (Fin n) => i ∉ x).filter
        fun x => ¬ b i + linForm (a i) x = 1).card := by
    refine card_nbij' (flipCoord j) (flipCoord j) ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_coe, mem_filter, mem_filter] at hx ⊢
      refine ⟨⟨mem_univ _, by rw [mem_flip_of_ne hne]; exact hx.1.2⟩, ?_⟩
      rw [linForm_flip, hij, ← add_assoc, hx.2]
      decide
    · intro x hx
      rw [mem_coe, mem_filter, mem_filter] at hx ⊢
      refine ⟨⟨mem_univ _, by rw [mem_flip_of_ne hne]; exact hx.1.2⟩, ?_⟩
      rw [linForm_flip, hij, ← add_assoc, zmod2_eq_zero_of_ne_one hx.2]
      decide
    · intro x _
      exact flip_flip j x
    · intro x _
      exact flip_flip j x
  have hfilter : (univ.filter fun x : Finset (Fin n) => (i, x) ∈ affineSeed a b) =
      (univ.filter fun x : Finset (Fin n) => i ∉ x).filter
        fun x => b i + linForm (a i) x = 1 := by
    ext x
    simp [mem_affineSeed]
  rw [hfilter]
  omega

/-- **Seed size.** `2 |S(a, b)| ≤ (n + 1) 2^{n-1}`: at most one direction has no out-neighbour. -/
theorem two_mul_card_affineSeed_le (ha : IsTournament a) (b : Fin n → ZMod 2) :
    2 * (affineSeed a b).card ≤ (n + 1) * 2 ^ (n - 1) := by
  set Z := univ.filter fun i : Fin n => outNbrs a i = ∅ with hZ
  have hper : ∀ i, 2 * (univ.filter fun x : Finset (Fin n) => (i, x) ∈ affineSeed a b).card ≤
      2 ^ (n - 1) + if i ∈ Z then 2 ^ (n - 1) else 0 := by
    intro i
    by_cases hi : outNbrs a i = ∅
    · have hiZ : i ∈ Z := by
        rw [hZ, mem_filter]
        exact ⟨mem_univ _, hi⟩
      rw [ite_eq_left hiZ]
      have := card_dir_seed_le (a := a) b i
      omega
    · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hi
      have hij := mem_outNbrs.1 hj
      rw [two_mul_card_dir_seed b hij (ne_of_eq_one ha hij)]
      omega
  have hZ1 : Z.card ≤ 1 := card_filter_outNbrs_eq_empty_le_one ha
  calc 2 * (affineSeed a b).card
      = ∑ i, 2 * (univ.filter fun x : Finset (Fin n) => (i, x) ∈ affineSeed a b).card := by
        rw [card_eq_sum_dir, mul_sum]
    _ ≤ ∑ i, (2 ^ (n - 1) + if i ∈ Z then 2 ^ (n - 1) else 0) := sum_le_sum fun i _ => hper i
    _ = n * 2 ^ (n - 1) + Z.card * 2 ^ (n - 1) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_ite_mem,
          univ_inter, sum_const, smul_eq_mul]
    _ ≤ n * 2 ^ (n - 1) + 1 * 2 ^ (n - 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hZ1) _
    _ = (n + 1) * 2 ^ (n - 1) := by ring

/-! ### Assembly -/

/-- The real-number arithmetic of the final step. -/
theorem stability_arith (N m g s r e h : ℝ) (hN : 0 < N) (hm : 0 < m)
    (hgs : g + r = s + e + h) (hs : 2 * s ≤ (N + 1) * m) (he : e ≤ 32 * m)
    (hh : h ^ 2 ≤ 32 * r * (N * m)) :
    g / (N * m) ≤ 1 / 2 - r / (N * m) + 67 / N + Real.sqrt (32 * (r / (N * m))) := by
  have hD : 0 < N * m := mul_pos hN hm
  have hsqrt : h / (N * m) ≤ Real.sqrt (32 * (r / (N * m))) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc h ^ 2 ≤ 32 * r * (N * m) := hh
      _ = 32 * (r / (N * m)) * (N * m) ^ 2 := by field_simp
  have key : g / (N * m) ≤ 1 / 2 - r / (N * m) + 67 / N + h / (N * m) := by
    rw [div_le_iff₀ hD]
    have hexp : (1 / 2 - r / (N * m) + 67 / N + h / (N * m)) * (N * m) =
        N * m / 2 - r + 67 * m + h := by
      field_simp
    rw [hexp]
    nlinarith
  linarith

end AffineStability

open AffineStability TournamentCounting in
/-- **PROOF.md, Theorem 1.** For every affine odd-square seed `S = S(a, b)` (`a` a tournament)
and every square-free `G ⊆ Q_n`, `ρ(G) ≤ 1/2 − δ + 67/n + √(32 δ)` with
`δ = |S \ G| / (n 2^{n-1})`. -/
theorem affine_stability : Theorem1 := by
  intro n a b hn ha G hG hsf
  have hm : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hgs : ((G.card : ℕ) : ℝ) + ((affineSeed a b \ G).card : ℕ) =
      ((affineSeed a b).card : ℕ) + (((G \ affineSeed a b).filter (IsEasy a b)).card : ℕ) +
        (((G \ affineSeed a b).filter fun e => ¬ IsEasy a b e).card : ℕ) := by
    have h1 := card_inter_add_card_sdiff G (affineSeed a b)
    have h2 := card_inter_add_card_sdiff (affineSeed a b) G
    have h3 := card_filter_add_card_filter_not (s := G \ affineSeed a b) (IsEasy a b)
    rw [inter_comm] at h1
    exact_mod_cast (by omega : G.card + (affineSeed a b \ G).card =
      (affineSeed a b).card + ((G \ affineSeed a b).filter (IsEasy a b)).card +
        ((G \ affineSeed a b).filter fun e => ¬ IsEasy a b e).card)
  have hs : 2 * (((affineSeed a b).card : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * 2 ^ (n - 1) := by
    exact_mod_cast two_mul_card_affineSeed_le ha b
  have he : ((((G \ affineSeed a b).filter (IsEasy a b)).card : ℕ) : ℝ) ≤ 32 * 2 ^ (n - 1) := by
    have h1 : ((G \ affineSeed a b).filter (IsEasy a b)).card ≤
        ((cubeEdges n).filter (IsEasy a b)).card :=
      card_le_card (filter_subset_filter _ (sdiff_subset.trans hG))
    have h2 := card_easy_le ha b hn
    have h3 : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    exact_mod_cast (by omega : ((G \ affineSeed a b).filter (IsEasy a b)).card ≤
      32 * 2 ^ (n - 1))
  have hh : ((((G \ affineSeed a b).filter fun e => ¬ IsEasy a b e).card : ℕ) : ℝ) ^ 2 ≤
      32 * (((affineSeed a b \ G).card : ℕ) : ℝ) * ((n : ℝ) * 2 ^ (n - 1)) := by
    have h1 := card_hard_sq_le (b := b) ha hG hsf
    have h2 : (n - 1) * (affineSeed a b \ G).card ≤ n * (affineSeed a b \ G).card :=
      Nat.mul_le_mul_right _ (Nat.sub_le n 1)
    have h3 : ((G \ affineSeed a b).filter fun e => ¬ IsEasy a b e).card ^ 2 ≤
        32 * (affineSeed a b \ G).card * (n * 2 ^ (n - 1)) := by
      calc ((G \ affineSeed a b).filter fun e => ¬ IsEasy a b e).card ^ 2
          ≤ 2 ^ (n - 1) * (32 * ((n - 1) * (affineSeed a b \ G).card)) := h1
        _ ≤ 2 ^ (n - 1) * (32 * (n * (affineSeed a b \ G).card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
        _ = 32 * (affineSeed a b \ G).card * (n * 2 ^ (n - 1)) := by ring
    exact_mod_cast h3
  exact stability_arith (n : ℝ) (2 ^ (n - 1)) _ _ _ _ _ hN hm hgs hs he hh

end MathProofs.Erdos86.Barriers

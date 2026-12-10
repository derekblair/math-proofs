import MathProofs.Erdos86.Barriers.TransitiveExact
import MathProofs.Erdos86.Barriers.TournamentRank
import MathProofs.Erdos86.Barriers.TournamentCounting
import MathProofs.Erdos86.Barriers.AffineCounting

/-!
# Blocking squares of affine seeds

The counting steps shared by the proofs of PROOF.md Theorems 1 and 4. Throughout, `a` is a
coefficient matrix over `F₂`, `b` a vector of affine constants, `S = S(a, b)` the affine seed and
`f_j(x) = b_j + Σ_{k ∈ x} a_{jk}`.

* Tournament rows (`card_lowWeight_rows_mul_le`, `card_zeroSet_mul_le`): let `O` be a set of
  directions on which `a` induces a tournament. The affine map `x ↦ (f_j(x))_{j ∈ O}` has rank at
  least `(|O| − 1)/2` (`TournamentRank`). By `AffineCounting`, few vertices give it at most
  `|O|/16` ones, and at most `2^{n − ⌊|O|/2⌋}` give it no ones.
* Blocker systems (`IsBlockerSystem a C`): each direction `i` gets a set `C i` of candidate
  blockers `j`, with `a_{ij} = 1` and `a_{ji} = 0`. Theorem 1 takes `C i = O_i`, the
  out-neighbourhood of `i` in the tournament `a`. Theorem 4 takes one representative of each
  out-neighbour block of the block of `i`. The theorems on arbitrary square-free affine seeds take
  a largest tournament among the out-neighbours (no deletions) and all non-constant out-neighbours
  (with deletions). Only the rank-based counts need `a` to induce a tournament on `C i`; they
  take that as a separate hypothesis.
* Blocking (`blocked_square_seed`): let `(i, x)` be a non-seed edge and `j ∈ C i` with
  `f_j(x) = 1`. Then the other three edges of the `(i, j)`-square through `(i, x)` are seed edges.
  Without deletions an added edge therefore has no blockers (`blockers_eq_empty_of_subset`).
* Charging (`sum_card_blockers_le`): for square-free `G`, `Σ_{e ∈ G \ S} k(e) ≤ (n − 1)|S \ G|`,
  where `k(e)` is the number of blockers of `e`. Code each blocking pair by a seed edge of its
  square that is missing from `G`, together with the other direction of the square. The code is
  injective, because a blocked square has exactly one non-seed edge.
* Halving (`card_filter_blockers_halve`): the blockers of `(i, x)` do not depend on bit `i`, so
  any condition on their number holds at the same number of vertices with `i ∉ x` and `i ∈ x`.
* Easy edges (`card_easy_dir_mul_le`): call `(i, x)` easy when `16 k(i, x) ≤ |C i|`. If `a`
  induces a tournament on `C i`, then `#{x ∌ i | (i, x) easy} · 16^{|C i|} ≤ 15^{|C i|} · 2^n`.
* Hard edges (`sum_hard_weight_le`): the added edges `e` that are not easy have
  `2 |C e.1| + 1 ≤ 32 k(e)`, so by charging their weights `2 |C e.1| + 1` sum to at most
  `32 (n − 1) |S \ G|`.
* Seed size (`two_mul_card_affineSeed_add_le`): with zero diagonal, call a direction constant
  when it has no `j` with `a_{ij} = 1`. If at most one constant direction has `b_i = 1`, and `k₀`
  constant directions have `b_i = 0`, then `2 |S| + k₀ 2^{n-1} ≤ (n + 1) 2^{n-1}`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset
open scoped Matrix

namespace BlockingSquares

open TransitiveExact TournamentCounting TournamentRank AffineCounting

variable {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}

/-! ### Vertices as vectors, and rows inducing a tournament -/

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

/-- The coefficient rows `j ∈ O` of the forms `f_j`, with columns all directions. -/
def rowMatrix (a : Fin n → Fin n → ZMod 2) (O : Finset (Fin n)) : Matrix O (Fin n) (ZMod 2) :=
  Matrix.of fun j k => a j k

theorem rowMatrix_mulVec_indicator (a : Fin n → Fin n → ZMod 2) (O : Finset (Fin n))
    (x : Finset (Fin n)) (j : O) : (rowMatrix a O *ᵥ indicator x) j = linForm (a j) x := by
  simp only [Matrix.mulVec, dotProduct, rowMatrix, Matrix.of_apply, indicator, mul_ite, mul_one,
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

/-- `a` induces a tournament on `O`: `a_{jk} + a_{kj} = 1` for distinct `j, k ∈ O`. -/
def InducesTournament (a : Fin n → Fin n → ZMod 2) (O : Finset (Fin n)) : Prop :=
  ∀ j ∈ O, ∀ k ∈ O, j ≠ k → a j k + a k j = 1

/-- Rows inducing a tournament have rank at least `(|O| − 1)/2` (`TournamentRank`). -/
theorem card_sub_one_le_two_mul_rank (hdiag : ∀ k, a k k = 0) {O : Finset (Fin n)}
    (hO : InducesTournament a O) : O.card - 1 ≤ 2 * (rowMatrix a O).rank := by
  have h := tournament_rank_ge (fun j k : O => a j k) (fun j => hdiag j)
    (fun j k hjk => hO j j.2 k k.2 fun h => hjk (Subtype.ext h))
  rw [Fintype.card_coe] at h
  exact h.trans (Nat.mul_le_mul_left 2 (Matrix.rank_submatrix_le (rowMatrix a O) id Subtype.val))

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

/-- **Small weight on tournament rows.** The vertices `x` with at most `|O|/16` of the forms
`f_j`, `j ∈ O`, equal to `1` number at most `2 · (15/16)^{|O|} · 2^n`. -/
theorem card_lowWeight_rows_mul_le (hdiag : ∀ k, a k k = 0) {O : Finset (Fin n)}
    (hO : InducesTournament a O) (b : Fin n → ZMod 2) :
    (univ.filter fun x : Finset (Fin n) =>
        16 * (O.filter fun j => b j + linForm (a j) x = 1).card ≤ O.card).card * 16 ^ O.card ≤
      2 * 15 ^ O.card * 2 ^ n := by
  set d := O.card with hd
  set r := (rowMatrix a O).rank with hr
  set W := (univ.filter fun w : O → ZMod 2 =>
    16 * (univ.filter fun j => w j = 1).card ≤ Fintype.card O).card with hW
  set Cnt := (univ.filter fun x : Finset (Fin n) =>
    16 * (O.filter fun j => b j + linForm (a j) x = 1).card ≤ d).card with hCnt
  have hcnt : Cnt = (univ.filter fun v : Fin n → ZMod 2 =>
      16 * (univ.filter fun j => ((fun j : O => b j) + rowMatrix a O *ᵥ v) j = 1).card ≤
        Fintype.card O).card := by
    refine card_equiv indicatorEquiv fun x => ?_
    simp only [mem_filter, mem_univ, true_and]
    have hfilt : (univ.filter fun j : O =>
        ((fun j : O => b j) + rowMatrix a O *ᵥ indicatorEquiv x) j = 1) =
        univ.filter fun j : O => b j + linForm (a j) x = 1 := by
      ext j
      simp only [mem_filter, mem_univ, true_and, Pi.add_apply]
      rw [show indicatorEquiv x = indicator x from rfl, rowMatrix_mulVec_indicator]
    rw [hfilt, card_univ_filter_coe O (fun j => b j + linForm (a j) x = 1), Fintype.card_coe]
  have hfib : Cnt * 2 ^ r ≤ W * 2 ^ n := by
    have h := card_filter_affine_mul_le (rowMatrix a O) (fun j : O => b j)
      (fun w => 16 * (univ.filter fun j => w j = 1).card ≤ Fintype.card O)
    rw [Fintype.card_fin] at h
    rw [hcnt]
    exact h
  have hrank : d - 1 ≤ 2 * r := card_sub_one_le_two_mul_rank hdiag hO
  have hw : W * 16 ^ d ≤ 17 ^ d * 16 ^ (d / 16) := by
    have h := card_lowWeight_mul_le (κ := O) (t := 16) (by norm_num)
    rw [Fintype.card_coe] at h
    rw [hW]
    convert h using 3
    rw [Fintype.card_coe]
  have hr2 : d / 2 ≤ r := by omega
  have key : Cnt * 16 ^ d * 2 ^ r ≤ 2 * 15 ^ d * 2 ^ n * 2 ^ r := by
    calc Cnt * 16 ^ d * 2 ^ r = Cnt * 2 ^ r * 16 ^ d := by ring
      _ ≤ W * 2 ^ n * 16 ^ d := Nat.mul_le_mul_right _ hfib
      _ = W * 16 ^ d * 2 ^ n := by ring
      _ ≤ 17 ^ d * 16 ^ (d / 16) * 2 ^ n := Nat.mul_le_mul_right _ hw
      _ ≤ 2 * 15 ^ d * 2 ^ (d / 2) * 2 ^ n := Nat.mul_le_mul_right _ (pow_seventeen_le d)
      _ ≤ 2 * 15 ^ d * 2 ^ r * 2 ^ n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hr2))
      _ = 2 * 15 ^ d * 2 ^ n * 2 ^ r := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- **Zero set of tournament rows.** At most `2^{n − ⌊|O|/2⌋}` vertices have `f_j(x) = 0` for
every `j ∈ O`. -/
theorem card_zeroSet_mul_le (hdiag : ∀ k, a k k = 0) {O : Finset (Fin n)}
    (hO : InducesTournament a O) (b : Fin n → ZMod 2) :
    (univ.filter fun x : Finset (Fin n) => ∀ j ∈ O, b j + linForm (a j) x = 0).card *
      2 ^ (O.card / 2) ≤ 2 ^ n := by
  set r := (rowMatrix a O).rank with hr
  have hcnt : (univ.filter fun x : Finset (Fin n) => ∀ j ∈ O, b j + linForm (a j) x = 0).card =
      (univ.filter fun v : Fin n → ZMod 2 => (fun j : O => b j) + rowMatrix a O *ᵥ v = 0).card := by
    refine card_equiv indicatorEquiv fun x => ?_
    simp only [mem_filter, mem_univ, true_and]
    rw [show indicatorEquiv x = indicator x from rfl]
    constructor
    · intro h
      funext j
      rw [Pi.add_apply, rowMatrix_mulVec_indicator, Pi.zero_apply]
      exact h j j.2
    · intro h j hj
      have h' := congrFun h ⟨j, hj⟩
      rwa [Pi.add_apply, rowMatrix_mulVec_indicator, Pi.zero_apply] at h'
  have hfib := card_filter_affine_mul_le (rowMatrix a O) (fun j : O => b j) (fun w => w = 0)
  rw [Fintype.card_fin, filter_eq' univ (0 : O → ZMod 2), ite_eq_left (mem_univ _), card_singleton,
    one_mul] at hfib
  have hrank : O.card - 1 ≤ 2 * r := card_sub_one_le_two_mul_rank hdiag hO
  have hr2 : O.card / 2 ≤ r := by omega
  rw [hcnt]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hr2)).trans hfib

/-! ### Blocker systems -/

/-- Candidate blockers: `a` has zero diagonal, and `a_{ij} = 1` and `a_{ji} = 0` for every
`j ∈ C i`. -/
structure IsBlockerSystem (a : Fin n → Fin n → ZMod 2) (C : Fin n → Finset (Fin n)) : Prop where
  diag : ∀ k, a k k = 0
  out : ∀ i, ∀ j ∈ C i, a i j = 1
  back : ∀ i, ∀ j ∈ C i, a j i = 0

variable {C : Fin n → Finset (Fin n)}

theorem IsBlockerSystem.ne (hC : IsBlockerSystem a C) {i j : Fin n} (hj : j ∈ C i) : i ≠ j := by
  rintro rfl
  have h := hC.out i i hj
  rw [hC.diag i] at h
  exact absurd h (by decide)

/-- The blockers of `e = (i, x)`: the `j ∈ C i` with `f_j(x) = 1`. -/
def blockers (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (C : Fin n → Finset (Fin n))
    (e : Fin n × Finset (Fin n)) : Finset (Fin n) :=
  (C e.1).filter fun j => b j + linForm (a j) e.2 = 1

/-- An edge `(i, x)` is easy when at most `|C i| / 16` directions block it. -/
def IsEasy (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (C : Fin n → Finset (Fin n))
    (e : Fin n × Finset (Fin n)) : Prop :=
  16 * (blockers a b C e).card ≤ (C e.1).card

instance (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (C : Fin n → Finset (Fin n)) :
    DecidablePred (IsEasy a b C) :=
  fun e => by unfold IsEasy; infer_instance

/-- A form ignores bit `k` when its coefficient `c_k` vanishes. -/
theorem linForm_erase_of_eq_zero {c : Fin n → ZMod 2} {k : Fin n} (hk : c k = 0)
    (x : Finset (Fin n)) : linForm c (x.erase k) = linForm c x := by
  by_cases hx : k ∈ x
  · have h := linForm_insert c (notMem_erase k x)
    rw [insert_erase hx, hk, add_zero] at h
    exact h.symm
  · rw [erase_eq_of_notMem hx]

/-- The blockers of `(i, x)` do not depend on bit `i`, because `a_{ji} = 0` for `j ∈ C i`. -/
theorem blockers_flip (hC : IsBlockerSystem a C) (i : Fin n) (x : Finset (Fin n)) :
    blockers a b C (i, flipCoord i x) = blockers a b C (i, x) := by
  ext j
  simp only [blockers, mem_filter]
  constructor
  · rintro ⟨hj, h⟩
    exact ⟨hj, by rwa [linForm_flip, hC.back i j hj, add_zero] at h⟩
  · rintro ⟨hj, h⟩
    exact ⟨hj, by rwa [linForm_flip, hC.back i j hj, add_zero]⟩

/-- Flipping a bit `j` with `a_{ij} = 1` turns a non-seed `i`-edge into a seed edge. -/
theorem flip_mem_affineSeed {i j : Fin n} {x : Finset (Fin n)} (hne : i ≠ j) (hij : a i j = 1)
    (hix : i ∉ x) (hns : (i, x) ∉ affineSeed a b) : (i, flipCoord j x) ∈ affineSeed a b := by
  have hfi : b i + linForm (a i) x = 0 := by
    rw [mem_affineSeed] at hns
    exact zmod2_eq_zero_of_ne_one fun h => hns ⟨hix, h⟩
  rw [mem_affineSeed]
  refine ⟨by rw [mem_flip_of_ne hne]; exact hix, ?_⟩
  rw [linForm_flip, hij, ← add_assoc, hfi, zero_add]

/-- **Blocking.** Let `(i, x)` be a non-seed edge and `j` a blocker of it. The other three edges
of the `(i, j)`-square through `(i, x)` are seed edges: the opposite `i`-edge `(i, x △ {j})` and
the two `j`-edges `(j, x \ {j})` and `(j, (x \ {j}) ∪ {i})`. -/
theorem blocked_square_seed (hC : IsBlockerSystem a C) {i j : Fin n} {x : Finset (Fin n)}
    (hix : i ∉ x) (hns : (i, x) ∉ affineSeed a b) (hj : j ∈ blockers a b C (i, x)) :
    (i, flipCoord j x) ∈ affineSeed a b ∧ (j, x.erase j) ∈ affineSeed a b ∧
      (j, insert i (x.erase j)) ∈ affineSeed a b := by
  rw [blockers, mem_filter] at hj
  obtain ⟨hjC, hfj⟩ := hj
  have hne : i ≠ j := hC.ne hjC
  have hji : a j i = 0 := hC.back i j hjC
  have hiz : i ∉ x.erase j := fun h => hix (mem_of_mem_erase h)
  refine ⟨flip_mem_affineSeed hne (hC.out i j hjC) hix hns, ?_, ?_⟩
  · rw [mem_affineSeed]
    exact ⟨notMem_erase j x, by rw [linForm_erase_of_eq_zero (hC.diag j)]; exact hfj⟩
  · rw [mem_affineSeed]
    refine ⟨?_, ?_⟩
    · rw [mem_insert]
      rintro (h | h)
      · exact hne h.symm
      · exact notMem_erase j x h
    · rw [linForm_insert (a j) hiz, hji, add_zero, linForm_erase_of_eq_zero (hC.diag j)]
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

/-- **No deletions.** If `S(a, b) ⊆ G` and `G` is square-free, an added edge has no
blockers. -/
theorem blockers_eq_empty_of_subset (hC : IsBlockerSystem a C)
    {G : Finset (Fin n × Finset (Fin n))} (hSG : affineSeed a b ⊆ G) (hG : G ⊆ cubeEdges n)
    (hsf : SquareFree G) {e : Fin n × Finset (Fin n)} (he : e ∈ G \ affineSeed a b) :
    blockers a b C e = ∅ := by
  obtain ⟨i, x⟩ := e
  rw [mem_sdiff] at he
  have hix : i ∉ x := mem_cubeEdges.1 (hG he.1)
  refine eq_empty_iff_forall_notMem.2 fun j hj => ?_
  obtain ⟨h1, h2, h3⟩ := blocked_square_seed hC hix he.2 hj
  exact blocked_square_not_full hsf (hC.ne (mem_filter.1 hj).1) hix he.1
    ⟨hSG h1, hSG h2, hSG h3⟩

/-! ### Charging blocked squares to deleted seed edges -/

/-- The blocking pairs `⟨e, j⟩`: `e ∈ G \ S(a, b)` and `j` blocks `e`. -/
def blockPairs (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (C : Fin n → Finset (Fin n))
    (G : Finset (Fin n × Finset (Fin n))) : Finset (Σ _ : Fin n × Finset (Fin n), Fin n) :=
  (G \ affineSeed a b).sigma fun e => blockers a b C e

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
theorem chargeCode_spec (hC : IsBlockerSystem a C) {G : Finset (Fin n × Finset (Fin n))}
    (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) {p : Σ _ : Fin n × Finset (Fin n), Fin n}
    (hp : p ∈ blockPairs a b C G) :
    chargeCode G p ∈ deletedSquares a b G ∧ squareOf (chargeCode G p) = squareOf p := by
  obtain ⟨⟨i, x⟩, j⟩ := p
  rw [blockPairs, mem_sigma, mem_sdiff] at hp
  obtain ⟨⟨heG, heS⟩, hj⟩ := hp
  have hix : i ∉ x := mem_cubeEdges.1 (hG heG)
  have hne : i ≠ j := hC.ne (mem_filter.1 hj).1
  obtain ⟨hs1, hs2, hs3⟩ := blocked_square_seed hC hix heS hj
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
theorem eq_of_squareOf_eq (hC : IsBlockerSystem a C) {G : Finset (Fin n × Finset (Fin n))}
    (hG : G ⊆ cubeEdges n) {p p' : Σ _ : Fin n × Finset (Fin n), Fin n}
    (hp : p ∈ blockPairs a b C G) (hp' : p' ∈ blockPairs a b C G)
    (h : squareOf p = squareOf p') : p = p' := by
  obtain ⟨⟨i, x⟩, j⟩ := p
  obtain ⟨⟨i', x'⟩, j'⟩ := p'
  rw [blockPairs, mem_sigma, mem_sdiff] at hp hp'
  obtain ⟨⟨heG, heS⟩, hj⟩ := hp
  obtain ⟨⟨-, heS'⟩, hj'⟩ := hp'
  have hix : i ∉ x := mem_cubeEdges.1 (hG heG)
  have hne' : i' ≠ j' := hC.ne (mem_filter.1 hj').1
  obtain ⟨hs1, hs2, hs3⟩ := blocked_square_seed hC hix heS hj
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

/-- **Charging.** `Σ_{e ∈ G \ S} k(e) ≤ (n − 1) |S \ G|`. -/
theorem sum_card_blockers_le (hC : IsBlockerSystem a C) {G : Finset (Fin n × Finset (Fin n))}
    (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) :
    ∑ e ∈ G \ affineSeed a b, (blockers a b C e).card ≤ (n - 1) * (affineSeed a b \ G).card := by
  have h1 : ∑ e ∈ G \ affineSeed a b, (blockers a b C e).card = (blockPairs a b C G).card := by
    rw [blockPairs, card_sigma]
  have h2 : (deletedSquares a b G).card = (n - 1) * (affineSeed a b \ G).card := by
    rw [deletedSquares, card_sigma]
    have h : ∀ d ∈ affineSeed a b \ G, (univ.erase d.1).card = n - 1 := fun d _ => by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]
  rw [h1, ← h2]
  refine card_le_card_of_injOn (chargeCode G) ?_ ?_
  · intro p hp
    exact mem_coe.2 (chargeCode_spec hC hG hsf (mem_coe.1 hp)).1
  · intro p hp p' hp' hpp'
    have hs := (chargeCode_spec hC hG hsf (mem_coe.1 hp)).2
    have hs' := (chargeCode_spec hC hG hsf (mem_coe.1 hp')).2
    exact eq_of_squareOf_eq hC hG (mem_coe.1 hp) (mem_coe.1 hp') (by rw [← hs, hpp', hs'])

/-! ### Easy edges in one direction -/

/-- **Halving.** Flipping bit `i` preserves the blockers of `(i, x)`. So, for any condition `P`
on their number, exactly half of the vertices where `P` holds have `i ∉ x`. -/
theorem card_filter_blockers_halve (hC : IsBlockerSystem a C) (b : Fin n → ZMod 2) (i : Fin n)
    (P : ℕ → Prop) [DecidablePred P] :
    2 * (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ P (blockers a b C (i, x)).card).card =
      (univ.filter fun x : Finset (Fin n) => P (blockers a b C (i, x)).card).card := by
  have hP : ∀ x, P (blockers a b C (i, flipCoord i x)).card ↔ P (blockers a b C (i, x)).card :=
    fun x => by rw [blockers_flip hC]
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter fun x : Finset (Fin n) => P (blockers a b C (i, x)).card) (fun x => i ∉ x)
  rw [filter_filter, filter_filter] at hsplit
  have h1 : (univ.filter fun x : Finset (Fin n) => P (blockers a b C (i, x)).card ∧ i ∉ x) =
      univ.filter fun x : Finset (Fin n) => i ∉ x ∧ P (blockers a b C (i, x)).card := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  have h2 : (univ.filter fun x : Finset (Fin n) =>
        P (blockers a b C (i, x)).card ∧ ¬ i ∉ x).card =
      (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ P (blockers a b C (i, x)).card).card := by
    refine card_nbij' (flipCoord i) (flipCoord i) ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_coe, mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [mem_flip_self]
        exact hx.2.2
      · rw [hP]
        exact hx.2.1
    · intro x hx
      rw [mem_coe, mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [hP]
        exact hx.2.2
      · rw [mem_flip_self]
        exact not_not.2 hx.2.1
    · intro x _
      exact flip_flip i x
    · intro x _
      exact flip_flip i x
  rw [h1, h2] at hsplit
  omega

/-- Half of the easy edges in direction `i` have `i ∉ x`. -/
theorem card_easy_halve (hC : IsBlockerSystem a C) (b : Fin n → ZMod 2) (i : Fin n) :
    2 * (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b C (i, x)).card =
      (univ.filter fun x : Finset (Fin n) => IsEasy a b C (i, x)).card :=
  card_filter_blockers_halve hC b i fun k => 16 * k ≤ (C i).card

/-- **Easy edges in one direction.** If `a` induces a tournament on `C i`, then
`#{x ∌ i | (i, x) easy} · 16^{|C i|} ≤ 15^{|C i|} · 2^n`. -/
theorem card_easy_dir_mul_le (hC : IsBlockerSystem a C) (b : Fin n → ZMod 2) (i : Fin n)
    (hT : InducesTournament a (C i)) :
    (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b C (i, x)).card *
        16 ^ (C i).card ≤ 15 ^ (C i).card * 2 ^ n := by
  have hhalf := card_easy_halve hC b i
  have hrows := card_lowWeight_rows_mul_le hC.diag hT b
  have heq : (univ.filter fun x : Finset (Fin n) => IsEasy a b C (i, x)) =
      univ.filter fun x : Finset (Fin n) =>
        16 * ((C i).filter fun j => b j + linForm (a j) x = 1).card ≤ (C i).card := rfl
  rw [← heq, ← hhalf] at hrows
  have key : (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b C (i, x)).card *
      16 ^ (C i).card * 2 ≤ 15 ^ (C i).card * 2 ^ n * 2 := by
    calc (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b C (i, x)).card *
          16 ^ (C i).card * 2
        = 2 * (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b C (i, x)).card *
          16 ^ (C i).card := by ring
      _ ≤ 2 * 15 ^ (C i).card * 2 ^ n := hrows
      _ = 15 ^ (C i).card * 2 ^ n * 2 := by ring
  exact Nat.le_of_mul_le_mul_right key (by norm_num)

/-! ### Hard edges -/

/-- A set of cube edges has at most `2^{n-1}` edges in each direction. -/
theorem card_filter_fst_eq_le {E : Finset (Fin n × Finset (Fin n))} (hE : E ⊆ cubeEdges n)
    (i : Fin n) : (E.filter fun e => e.1 = i).card ≤ 2 ^ (n - 1) := by
  rw [← card_filter_not_mem i]
  refine card_le_card_of_injOn (fun e => e.2) ?_ ?_
  · intro e he
    rw [mem_coe, mem_filter] at he
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have h := mem_cubeEdges.1 (hE he.1)
    rw [he.2] at h
    exact h
  · intro e he e' he' h
    rw [mem_coe, mem_filter] at he he'
    exact Prod.ext (he.2.trans he'.2.symm) h

/-- **Hard additions.** The added edges `e` that are not easy have `2 |C e.1| + 1 ≤ 32 k(e)`, so
`Σ_{e hard} (2 |C e.1| + 1) ≤ 32 (n − 1) R`. -/
theorem sum_hard_weight_le (hC : IsBlockerSystem a C) {G : Finset (Fin n × Finset (Fin n))}
    (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) :
    ∑ e ∈ (G \ affineSeed a b).filter (fun e => ¬ IsEasy a b C e), (2 * (C e.1).card + 1) ≤
      32 * ((n - 1) * (affineSeed a b \ G).card) := by
  calc ∑ e ∈ (G \ affineSeed a b).filter (fun e => ¬ IsEasy a b C e), (2 * (C e.1).card + 1)
      ≤ ∑ e ∈ (G \ affineSeed a b).filter (fun e => ¬ IsEasy a b C e),
          32 * (blockers a b C e).card := by
        refine sum_le_sum fun e he => ?_
        have h := (mem_filter.1 he).2
        unfold IsEasy at h
        omega
    _ ≤ ∑ e ∈ G \ affineSeed a b, 32 * (blockers a b C e).card :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = 32 * ∑ e ∈ G \ affineSeed a b, (blockers a b C e).card := by rw [← mul_sum]
    _ ≤ 32 * ((n - 1) * (affineSeed a b \ G).card) :=
        Nat.mul_le_mul_left _ (sum_card_blockers_le hC hG hsf)

/-! ### The size of the seed -/

/-- A direction carries at most `2^{n-1}` seed edges. -/
theorem card_dir_seed_le (b : Fin n → ZMod 2) (i : Fin n) :
    (univ.filter fun x : Finset (Fin n) => (i, x) ∈ affineSeed a b).card ≤ 2 ^ (n - 1) := by
  rw [← card_filter_not_mem i]
  exact card_le_card fun x hx => by
    rw [mem_filter] at hx ⊢
    exact ⟨mem_univ _, (mem_affineSeed.1 hx.2).1⟩

/-- A direction `i` with some `j ≠ i`, `a_{ij} = 1`, carries exactly `2^{n-2}` seed edges:
flipping bit `j` exchanges the seed and the non-seed edges of direction `i`. -/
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

/-- A direction `i` with no `j`, `a_{ij} = 1`, has the constant form `f_i ≡ b_i`. -/
theorem linForm_eq_zero_of_outNbrs_eq_empty {i : Fin n} (hi : outNbrs a i = ∅)
    (x : Finset (Fin n)) : linForm (a i) x = 0 :=
  sum_eq_zero fun k _ => zmod2_eq_zero_of_ne_one fun h =>
    (eq_empty_iff_forall_notMem.1 hi k) (mem_outNbrs.2 h)

/-- **Seed size.** Let `a` have zero diagonal, and call `i` constant when `outNbrs a i = ∅`, so
that `f_i ≡ b_i`. If at most one constant direction has `b_i = 1`, then
`2 |S(a, b)| + k₀ 2^{n-1} ≤ (n + 1) 2^{n-1}`, where `k₀` counts the constant directions with
`b_i = 0`. -/
theorem two_mul_card_affineSeed_add_le (hdiag : ∀ k, a k k = 0) (b : Fin n → ZMod 2)
    (hF : (univ.filter fun i => outNbrs a i = ∅ ∧ b i = 1).card ≤ 1) :
    2 * (affineSeed a b).card +
        (univ.filter fun i => outNbrs a i = ∅ ∧ b i = 0).card * 2 ^ (n - 1) ≤
      (n + 1) * 2 ^ (n - 1) := by
  set F := univ.filter fun i : Fin n => outNbrs a i = ∅ ∧ b i = 1 with hFdef
  set Z := univ.filter fun i : Fin n => outNbrs a i = ∅ ∧ b i = 0 with hZdef
  have hper : ∀ i, 2 * (univ.filter fun x : Finset (Fin n) => (i, x) ∈ affineSeed a b).card +
      (if i ∈ Z then 2 ^ (n - 1) else 0) ≤ 2 ^ (n - 1) + if i ∈ F then 2 ^ (n - 1) else 0 := by
    intro i
    by_cases hi : outNbrs a i = ∅
    · rcases zmod2_cases (b i) with hb | hb
      · have hiZ : i ∈ Z := mem_filter.2 ⟨mem_univ _, hi, hb⟩
        have h0 : (univ.filter fun x : Finset (Fin n) => (i, x) ∈ affineSeed a b) = ∅ := by
          refine filter_eq_empty_iff.2 fun x _ hx => ?_
          rw [mem_affineSeed, linForm_eq_zero_of_outNbrs_eq_empty hi, hb] at hx
          exact absurd hx.2 (by decide)
        rw [h0, ite_eq_left hiZ]
        simp
      · have hiF : i ∈ F := mem_filter.2 ⟨mem_univ _, hi, hb⟩
        have hiZ : i ∉ Z := fun h => by
          rw [mem_filter, hb] at h
          exact absurd h.2.2 (by decide)
        rw [ite_eq_right hiZ, ite_eq_left hiF]
        have := card_dir_seed_le (a := a) b i
        omega
    · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hi
      have hij := mem_outNbrs.1 hj
      have hne : i ≠ j := by
        rintro rfl
        rw [hdiag i] at hij
        exact absurd hij (by decide)
      have hiZ : i ∉ Z := fun h => hi (mem_filter.1 h).2.1
      rw [two_mul_card_dir_seed b hij hne, ite_eq_right hiZ]
      omega
  calc 2 * (affineSeed a b).card + Z.card * 2 ^ (n - 1)
      = ∑ i, (2 * (univ.filter fun x : Finset (Fin n) => (i, x) ∈ affineSeed a b).card +
          if i ∈ Z then 2 ^ (n - 1) else 0) := by
        rw [sum_add_distrib, ← mul_sum, ← card_eq_sum_dir, sum_ite_mem, univ_inter, sum_const,
          smul_eq_mul]
    _ ≤ ∑ i, (2 ^ (n - 1) + if i ∈ F then 2 ^ (n - 1) else 0) := sum_le_sum fun i _ => hper i
    _ = n * 2 ^ (n - 1) + F.card * 2 ^ (n - 1) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_ite_mem,
          univ_inter, sum_const, smul_eq_mul]
    _ ≤ n * 2 ^ (n - 1) + 1 * 2 ^ (n - 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hF) _
    _ = (n + 1) * 2 ^ (n - 1) := by ring

/-- **Seed size, one constant direction.** If `a` has zero diagonal and at most one direction
`i` has no `j` with `a_{ij} = 1`, then `2 |S(a, b)| ≤ (n + 1) 2^{n-1}`. -/
theorem two_mul_card_affineSeed_le (hdiag : ∀ k, a k k = 0)
    (hZ : (univ.filter fun i => outNbrs a i = ∅).card ≤ 1) (b : Fin n → ZMod 2) :
    2 * (affineSeed a b).card ≤ (n + 1) * 2 ^ (n - 1) := by
  have hF : (univ.filter fun i => outNbrs a i = ∅ ∧ b i = 1).card ≤ 1 :=
    (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩).trans hZ
  have := two_mul_card_affineSeed_add_le hdiag b hF
  omega

end BlockingSquares

end MathProofs.Erdos86.Barriers

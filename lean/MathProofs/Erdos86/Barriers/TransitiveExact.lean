import MathProofs.Erdos86.Barriers.Statements
import MathProofs.Erdos86.Barriers.C4Free

/-!
# PROOF.md Theorem 2: the exact extension optimum for the transitive seed

`transitive_exact : Theorem2` proves the `Statements.lean` proposition as stated there. Let `a` be
a transitive tournament (`a_{ij} = 1` iff `σ i < σ j`) and `n ≥ 2`. Over all affine constants `b`,
the largest square-free `G` with `S(a, b) ⊆ G ⊆ Q_n` has exactly `(n − 1) 2^{n-2} + ⌊2^{n+1}/3⌋`
edges.

Notation: the level of a direction `l` is `σ l`, and `t` is the top direction (`σ t = n − 1`).
Write `f_l(x) = b_l + Σ_{j ∈ x} a_{lj}`, so `(l, x) ∈ S(a, b)` iff `l ∉ x` and `f_l(x) = 1`.

The proof is self-contained. It does not follow PROOF.md's route (translation normalization,
the binomial tree and König's theorem); it counts directly.

*Upper bound.*
* Blocking (`seed_blocks`): a non-seed edge `(i, x)` of a square-free `G ⊇ S` forces `f_l(x) = 0`
  for every `l` above `i`. Otherwise the `(i, l)`-square at `x \ {l}` would be full.
* Uniqueness (`eq_of_forall_eq_zero`): suppose `f_l(x) = 0` on all levels `≥ K`. Then the bits of
  `x` at or below level `K` determine its bits above `K`, because consecutive forms differ in
  exactly one bit (`linForm_succ`).
* Fibres (`pair_fiber_card_le`, `pair_card_le`): take levels `k, k + 1` with directions `p, q`.
  Non-seed edges on these levels with the same trace below level `k` lie in one `(p, q)`-square.
  That square has three non-seed edges, and at most two of them fit in `G`. Hence these levels
  carry at most `2 · 2^k` non-seed edges. Level `0` carries at most one (`bottom_card_le`).
  Summing over pairs of levels gives `|G \ S| ≤ ⌊2^{n+1}/3⌋` (`nonseed_card_le`).
* Seed count (`card_affineSeed`): `|S| = (n − 1) 2^{n-2}`, plus `2^{n-1}` if `b_t = 1`. When
  `b_t = 1`, every `t`-edge is a seed edge, and blocking leaves no room for any non-seed edge.

*Construction.* The extremal graph is `S(a, 0) ∪ addedEdges σ`. An added edge `(l, y)` has every
bit of `y` below `l`, and satisfies a parity rule that alternates between levels. The graph is
square-free (`squareFree_seed_union`). It adds `2^{k+1}` edges on each pair of levels `k, k + 1`
with `k ≡ n (mod 2)`, plus one edge on level `0` when `n` is odd (`card_addedEdges_ge`).
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace TransitiveExact

variable {n : ℕ}

/-! ### `F₂` arithmetic, seed membership and linear forms -/

/-- Every element of `F₂` is `0` or `1`. -/
theorem zmod2_cases (v : ZMod 2) : v = 0 ∨ v = 1 := by
  revert v; decide

/-- In `F₂`, an element other than `1` is `0`. -/
theorem zmod2_eq_zero_of_ne_one {v : ZMod 2} (h : v ≠ 1) : v = 0 := by
  rcases zmod2_cases v with h' | h'
  · exact h'
  · exact absurd h' h

/-- `2 = 0` in `F₂`. -/
theorem zmod2_two : (2 : ZMod 2) = 0 := by decide

/-- Membership in the affine seed: `(l, x) ∈ S(a, b)` iff `l ∉ x` and `f_l(x) = 1`. -/
theorem mem_affineSeed {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2} {l : Fin n}
    {x : Finset (Fin n)} : (l, x) ∈ affineSeed a b ↔ l ∉ x ∧ b l + linForm (a l) x = 1 := by
  simp [affineSeed]

/-- Adding a new bit `m` to `w` adds the coefficient `c_m` to the linear form. -/
theorem linForm_insert (c : Fin n → ZMod 2) {m : Fin n} {w : Finset (Fin n)} (hm : m ∉ w) :
    linForm c (insert m w) = linForm c w + c m := by
  rw [linForm, linForm, sum_insert hm, add_comm]

/-- Flipping bit `m` adds the coefficient `c_m` to the linear form (characteristic `2`). -/
theorem linForm_flip (c : Fin n → ZMod 2) (m : Fin n) (w : Finset (Fin n)) :
    linForm c (flipCoord m w) = linForm c w + c m := by
  unfold flipCoord
  split_ifs with hm
  · have h := add_sum_erase w c hm
    unfold linForm
    linear_combination h - c m * zmod2_two
  · exact linForm_insert c hm

/-! ### Counting helpers -/

/-- At most two of three edges can lie in `G` if not all three do. -/
theorem card_le_two_of_forall {α : Type*} [DecidableEq α] {s G : Finset α} {A B C : α}
    (hs : ∀ e ∈ s, e = A ∨ e = B ∨ e = C) (hsG : s ⊆ G) (hn : ¬ (A ∈ G ∧ B ∈ G ∧ C ∈ G)) :
    s.card ≤ 2 := by
  have key : ∀ X Y Z : α, (∀ e ∈ s, e = X ∨ e = Y ∨ e = Z) → Z ∉ G → s.card ≤ 2 := by
    intro X Y Z h hZ
    calc s.card ≤ ({X, Y} : Finset α).card := card_le_card fun e he => by
            rcases h e he with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd (hsG he) hZ
      _ ≤ 2 := card_le_two
  by_cases hA : A ∈ G
  · by_cases hB : B ∈ G
    · exact key A B C hs fun hC => hn ⟨hA, hB, hC⟩
    · exact key A C B (fun e he => by rcases hs e he with h | h | h <;> tauto) hB
  · exact key B C A (fun e he => by rcases hs e he with h | h | h <;> tauto) hA

/-- The directions below level `k` (`k ≤ n`): there are exactly `k` of them. -/
theorem card_filter_level_lt (σ : Fin n ≃ Fin n) {k : ℕ} (hk : k ≤ n) :
    ((univ : Finset (Fin n)).filter (fun m => (σ m : ℕ) < k)).card = k := by
  have h1 : ((univ : Finset (Fin n)).filter (fun m => (σ m : ℕ) < k)).card =
      ((univ : Finset (Fin n)).filter (fun i : Fin n => (i : ℕ) < k)).card :=
    card_equiv σ (by intro i; simp)
  rw [h1, Fin.card_filter_val_lt]
  omega

/-- Splitting the edges below level `k + 2` into those below `k` and those on levels `k, k+1`. -/
theorem card_filter_lt_add_two (σ : Fin n ≃ Fin n) (N : Finset (Fin n × Finset (Fin n))) (k : ℕ) :
    (N.filter (fun e => (σ e.1 : ℕ) < k + 2)).card =
      (N.filter (fun e => (σ e.1 : ℕ) < k)).card +
        (N.filter (fun e => k ≤ (σ e.1 : ℕ) ∧ (σ e.1 : ℕ) < k + 2)).card := by
  rw [← card_union_eq_card_add_card.2 (disjoint_filter.2 fun e _ h1 h2 => by omega)]
  congr 1
  ext e
  simp only [mem_union, mem_filter]
  constructor
  · rintro ⟨he, h⟩
    by_cases h' : (σ e.1 : ℕ) < k
    · exact Or.inl ⟨he, h'⟩
    · exact Or.inr ⟨he, by omega, h⟩
  · rintro (⟨he, h⟩ | ⟨he, -, h⟩)
    · exact ⟨he, by omega⟩
    · exact ⟨he, h⟩

/-- Summing the pair bounds: `D(k) ≤ ⌊2^(k+1)/3⌋`. -/
theorem pair_induction_le (D : ℕ → ℕ) (n : ℕ) (h0 : D 0 = 0) (h1 : D 1 ≤ 1)
    (hstep : ∀ k, k + 2 ≤ n → D (k + 2) ≤ D k + 2 ^ (k + 1)) :
    ∀ k ≤ n, D k ≤ 2 ^ (k + 1) / 3 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | _ | k
    · simp [h0]
    · simpa using h1
    · show D (k + 2) ≤ 2 ^ (k + 2 + 1) / 3
      have h := ih k (by omega) (by omega)
      have hs := hstep k hk
      have h3 : 2 ^ (k + 2 + 1) / 3 = 2 ^ (k + 1) / 3 + 2 ^ (k + 1) := by
        rw [show 2 ^ (k + 2 + 1) = 2 ^ (k + 1) + 3 * 2 ^ (k + 1) by ring]
        exact Nat.add_mul_div_left _ _ (by norm_num)
      omega

/-- Summing the pair counts: `E(k) ≥ ⌊2^(k+1)/3⌋` for `k ≡ n (mod 2)`. -/
theorem pair_induction_ge (E : ℕ → ℕ) (n : ℕ) (h1 : n % 2 = 1 → 1 ≤ E 1)
    (hstep : ∀ k, k % 2 = n % 2 → k + 2 ≤ n → E k + 2 ^ (k + 1) ≤ E (k + 2)) :
    ∀ k ≤ n, k % 2 = n % 2 → 2 ^ (k + 1) / 3 ≤ E k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hkn
    rcases k with _ | _ | k
    · simp
    · show 2 ^ 2 / 3 ≤ E 1
      have h4 : 2 ^ 2 / 3 = 1 := by norm_num
      rw [h4]; exact h1 (by omega)
    · show 2 ^ (k + 2 + 1) / 3 ≤ E (k + 2)
      have h := ih k (by omega) (by omega) (by omega)
      have hs := hstep k (by omega) hk
      have h3 : 2 ^ (k + 2 + 1) / 3 = 2 ^ (k + 1) / 3 + 2 ^ (k + 1) := by
        rw [show 2 ^ (k + 2 + 1) = 2 ^ (k + 1) + 3 * 2 ^ (k + 1) by ring]
        exact Nat.add_mul_div_left _ _ (by norm_num)
      omega

/-! ### The transitive coefficient matrix -/

variable {a : Fin n → Fin n → ZMod 2} {σ : Fin n ≃ Fin n}

/-- For a transitive tournament, `a_{ij} = 0` unless `σ i < σ j`. -/
theorem coef_eq_zero (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0) {i j : Fin n}
    (h : ¬ σ i < σ j) : a i j = 0 := by
  rw [hσ, ite_eq_right h]

/-- For a transitive tournament, `a_{ij} = 1` when `σ i < σ j`. -/
theorem coef_eq_one (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0) {i j : Fin n}
    (h : σ i < σ j) : a i j = 1 := by
  rw [hσ, ite_eq_left h]

/-- Only the coordinates above `l` enter `f_l`. -/
theorem linForm_eq_zero (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0) {l : Fin n}
    {w : Finset (Fin n)} (hw : ∀ m ∈ w, ¬ σ l < σ m) : linForm (a l) w = 0 :=
  sum_eq_zero fun m hm => coef_eq_zero hσ (hw m hm)

/-- Consecutive directions: `f_l` and `f_j` for `σ j = σ l + 1` differ exactly by the bit `x_j`. -/
theorem linForm_succ (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0) {l j : Fin n}
    (h : (σ l : ℕ) + 1 = σ j) (w : Finset (Fin n)) :
    linForm (a l) w = linForm (a j) w + if j ∈ w then 1 else 0 := by
  unfold linForm
  rw [← sum_ite_eq' w j (fun _ => (1 : ZMod 2)), ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [hσ, hσ]
  by_cases hmj : m = j
  · subst hmj
    have h1 : σ l < σ m := by rw [Fin.lt_def]; omega
    simp [h1]
  · have hne : (σ m : ℕ) ≠ σ j := fun h' => hmj (σ.injective (Fin.ext h'))
    rw [ite_eq_right hmj, add_zero]
    simp only [Fin.lt_def]
    split_ifs <;> first | rfl | omega

/-- `f_l` ignores the coordinates at or below level `σ l`. -/
theorem linForm_erase_of_not_lt (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0) {l m : Fin n}
    (h : ¬ σ l < σ m) (w : Finset (Fin n)) : linForm (a l) (w.erase m) = linForm (a l) w := by
  by_cases hm : m ∈ w
  · have := add_sum_erase w (a l) hm
    rw [coef_eq_zero hσ h, zero_add] at this
    exact this
  · rw [erase_eq_of_notMem hm]

/-! ### Seed counts -/

/-- Every direction below the top carries exactly `2^(n-2)` seed edges: flipping the top bit `t`
toggles `f_i`. -/
theorem dir_card_seed (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0) (hn : 2 ≤ n)
    (b : Fin n → ZMod 2) {i t : Fin n} (ht : (σ t : ℕ) = n - 1) (hit : i ≠ t) :
    ((univ : Finset (Finset (Fin n))).filter (fun x => (i, x) ∈ affineSeed a b)).card =
      2 ^ (n - 2) := by
  have hlt : σ i < σ t := by
    have h1 := (σ i).isLt
    have h2 : (σ i : ℕ) ≠ σ t := fun h => hit (σ.injective (Fin.ext h))
    rw [Fin.lt_def]; omega
  have hait : a i t = 1 := coef_eq_one hσ hlt
  have hX : ((univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).card = 2 ^ (n - 1) :=
    card_filter_not_mem i
  have hsplit := card_filter_add_card_filter_not
    (s := (univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x))
    (fun x => b i + linForm (a i) x = 1)
  have heq : (((univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).filter
        (fun x => b i + linForm (a i) x = 1)).card =
      (((univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).filter
        (fun x => ¬ b i + linForm (a i) x = 1)).card := by
    refine card_nbij' (flipCoord t) (flipCoord t) ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_coe, mem_filter, mem_filter] at hx ⊢
      refine ⟨⟨mem_univ _, by rw [mem_flip_of_ne hit]; exact hx.1.2⟩, ?_⟩
      rw [linForm_flip, hait, ← add_assoc, hx.2]; decide
    · intro x hx
      rw [mem_coe, mem_filter, mem_filter] at hx ⊢
      refine ⟨⟨mem_univ _, by rw [mem_flip_of_ne hit]; exact hx.1.2⟩, ?_⟩
      rw [linForm_flip, hait, ← add_assoc, zmod2_eq_zero_of_ne_one hx.2]; decide
    · intro x _; exact flip_flip t x
    · intro x _; exact flip_flip t x
  have hfilter : (univ : Finset (Finset (Fin n))).filter (fun x => (i, x) ∈ affineSeed a b) =
      ((univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).filter
        (fun x => b i + linForm (a i) x = 1) := by
    ext x; simp [mem_affineSeed]
  rw [hfilter]
  have h2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [← pow_succ']; congr 1; omega
  omega

/-- The top direction `t` carries `2^(n-1)` seed edges if `b_t = 1` and none otherwise. -/
theorem dir_card_seed_top (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0)
    (b : Fin n → ZMod 2) {t : Fin n} (ht : (σ t : ℕ) = n - 1) :
    ((univ : Finset (Finset (Fin n))).filter (fun x => (t, x) ∈ affineSeed a b)).card =
      if b t = 1 then 2 ^ (n - 1) else 0 := by
  have htop : ∀ x : Finset (Fin n), linForm (a t) x = 0 := fun x =>
    linForm_eq_zero hσ fun m _ => by have := (σ m).isLt; rw [Fin.lt_def, ht]; omega
  split_ifs with hb
  · rw [← card_filter_not_mem t]
    congr 1; ext x; simp [mem_affineSeed, htop, hb]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro x _ hx
    rw [mem_affineSeed, htop, add_zero] at hx
    exact hb hx.2

/-- The size of a transitive seed. -/
theorem card_affineSeed (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0) (hn : 2 ≤ n)
    (b : Fin n → ZMod 2) {t : Fin n} (ht : (σ t : ℕ) = n - 1) :
    (affineSeed a b).card = (n - 1) * 2 ^ (n - 2) + if b t = 1 then 2 ^ (n - 1) else 0 := by
  rw [card_eq_sum_dir, ← add_sum_erase _ _ (mem_univ t), dir_card_seed_top hσ b ht]
  have : ∑ i ∈ univ.erase t,
      ((univ : Finset (Finset (Fin n))).filter (fun x => (i, x) ∈ affineSeed a b)).card =
      ∑ i ∈ univ.erase t, 2 ^ (n - 2) :=
    sum_congr rfl fun i hi => dir_card_seed hσ hn b ht (ne_of_mem_erase hi)
  rw [this, sum_const, card_univ_erase, smul_eq_mul, add_comm]

/-! ### The upper bound -/

section Upper

variable {b : Fin n → ZMod 2} {G : Finset (Fin n × Finset (Fin n))}

/-- In the `(i, l)`-square at `z` with `σ i < σ l` and `f_l(z) = 1`, both `l`-edges are seed
edges, so a square-free `G ⊇ S(a, b)` cannot contain both `i`-edges. -/
theorem not_both_of_seed (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0)
    (hSG : affineSeed a b ⊆ G) (hsf : SquareFree G) {i l : Fin n} {z : Finset (Fin n)}
    (hiz : i ∉ z) (hlz : l ∉ z) (hil : σ i < σ l) (hF : b l + linForm (a l) z = 1)
    (h1 : (i, z) ∈ G) (h2 : (i, insert l z) ∈ G) : False := by
  have hne : i ≠ l := by rintro rfl; exact lt_irrefl _ hil
  have hli : l ∉ insert i z := by
    rw [mem_insert, not_or]; exact ⟨hne.symm, hlz⟩
  have hF' : b l + linForm (a l) (insert i z) = 1 := by
    rw [linForm_insert _ hiz, coef_eq_zero hσ (not_lt_of_gt hil), add_zero]; exact hF
  exact hsf i l z hne hiz hlz
    ⟨h1, hSG (mem_affineSeed.2 ⟨hlz, hF⟩), hSG (mem_affineSeed.2 ⟨hli, hF'⟩), h2⟩

/-- **Blocking.** A non-seed edge `(i, x)` of a square-free `G ⊇ S(a, b)` forces `f_l(x) = 0`
for every direction `l` above `i`. -/
theorem seed_blocks (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0)
    (hSG : affineSeed a b ⊆ G) (hsf : SquareFree G) {i l : Fin n} {x : Finset (Fin n)}
    (hix : (i, x) ∈ G) (hi : i ∉ x) (hns : (i, x) ∉ affineSeed a b) (hil : σ i < σ l) :
    b l + linForm (a l) x = 0 := by
  have hFi : b i + linForm (a i) x = 0 :=
    zmod2_eq_zero_of_ne_one fun h => hns (mem_affineSeed.2 ⟨hi, h⟩)
  refine zmod2_eq_zero_of_ne_one fun hF => ?_
  have hall : a l l = 0 := coef_eq_zero hσ (lt_irrefl _)
  have hail : a i l = 1 := coef_eq_one hσ hil
  have hne : i ≠ l := by rintro rfl; exact lt_irrefl _ hil
  by_cases hl : l ∈ x
  · have hlz : l ∉ x.erase l := notMem_erase l x
    have hiz : i ∉ x.erase l := fun h => hi (mem_of_mem_erase h)
    have hx : x = insert l (x.erase l) := (insert_erase hl).symm
    rw [hx, linForm_insert _ hlz, hall, add_zero] at hF
    rw [hx, linForm_insert _ hlz, hail] at hFi
    rw [hx] at hix
    refine not_both_of_seed hσ hSG hsf hiz hlz hil hF
      (hSG (mem_affineSeed.2 ⟨hiz, ?_⟩)) hix
    linear_combination hFi - zmod2_two
  · have hil' : i ∉ insert l x := by
      rw [mem_insert, not_or]; exact ⟨hne, hi⟩
    refine not_both_of_seed hσ hSG hsf hi hl hil hF hix (hSG (mem_affineSeed.2 ⟨hil', ?_⟩))
    rw [linForm_insert _ hl, hail]
    linear_combination hFi

/-- A non-seed edge `(i, x)` of a square-free `G ⊇ S(a, b)` has `f_l(x) = 0` at every level
`≥ σ i`. -/
theorem forall_eq_zero_of_nonseed (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0)
    (hSG : affineSeed a b ⊆ G) (hsf : SquareFree G) {i : Fin n} {x : Finset (Fin n)}
    (hix : (i, x) ∈ G) (hi : i ∉ x) (hns : (i, x) ∉ affineSeed a b) :
    ∀ l, σ i ≤ σ l → b l + linForm (a l) x = 0 := by
  intro l hl
  rcases hl.lt_or_eq with h | h
  · exact seed_blocks hσ hSG hsf hix hi hns h
  · rw [← σ.injective h]
    exact zmod2_eq_zero_of_ne_one fun h' => hns (mem_affineSeed.2 ⟨hi, h'⟩)

/-- **Uniqueness.** If `f_l(x) = f_l(x') = 0` for every direction `l` at level `≥ K`, and `x`,
`x'` agree on the directions at level `≤ K`, then `x = x'`. -/
theorem eq_of_forall_eq_zero (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0) (b : Fin n → ZMod 2)
    (K : ℕ) {x x' : Finset (Fin n)}
    (hx : ∀ l, K ≤ (σ l : ℕ) → b l + linForm (a l) x = 0)
    (hx' : ∀ l, K ≤ (σ l : ℕ) → b l + linForm (a l) x' = 0)
    (hlow : ∀ j, (σ j : ℕ) ≤ K → (j ∈ x ↔ j ∈ x')) : x = x' := by
  ext j
  by_cases hj : (σ j : ℕ) ≤ K
  · exact hlow j hj
  have hjn := (σ j).isLt
  set l := σ.symm ⟨(σ j : ℕ) - 1, by omega⟩ with hl
  have hσl : (σ l : ℕ) = σ j - 1 := by rw [hl, Equiv.apply_symm_apply]
  have hlj : (σ l : ℕ) + 1 = σ j := by omega
  have e1 := hx l (by omega)
  have e2 := hx j (by omega)
  have e3 := hx' l (by omega)
  have e4 := hx' j (by omega)
  rw [linForm_succ hσ hlj] at e1 e3
  have key : (if j ∈ x then (1 : ZMod 2) else 0) = if j ∈ x' then 1 else 0 := by
    linear_combination e1 - e2 - e3 + e4
  by_cases h1 : j ∈ x <;> by_cases h2 : j ∈ x' <;> simp only [h1, h2, ite_true, ite_false] at key
  · exact iff_of_true h1 h2
  · exact absurd key (by decide)
  · exact absurd key (by decide)
  · exact iff_of_false h1 h2

/-- **Fibres.** On the levels `k, k+1`, the non-seed edges of `G` with a given trace below level
`k` are edges of one `(p, q)`-square (`σ p = k`, `σ q = k+1`) other than its seed `p`-edge;
square-freeness leaves at most two of them. -/
theorem pair_fiber_card_le (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0)
    (hSG : affineSeed a b ⊆ G) (hGQ : G ⊆ cubeEdges n) (hsf : SquareFree G) {k : ℕ}
    (hk : k + 1 < n) (y : Finset (Fin n)) :
    (((G \ affineSeed a b).filter (fun e => k ≤ (σ e.1 : ℕ) ∧ (σ e.1 : ℕ) < k + 2)).filter
      (fun e => e.2.filter (fun m => (σ m : ℕ) < k) = y)).card ≤ 2 := by
  set p := σ.symm ⟨k, by omega⟩ with hp
  set q := σ.symm ⟨k + 1, hk⟩ with hq
  have hσp : (σ p : ℕ) = k := by rw [hp, Equiv.apply_symm_apply]
  have hσq : (σ q : ℕ) = k + 1 := by rw [hq, Equiv.apply_symm_apply]
  have hpq : σ p < σ q := by rw [Fin.lt_def]; omega
  have hpq' : p ≠ q := by rintro h; rw [h] at hσp; omega
  have hdir : ∀ i : Fin n, k ≤ (σ i : ℕ) → (σ i : ℕ) < k + 2 → i = p ∨ i = q := by
    intro i h1 h2
    rcases (show (σ i : ℕ) = k ∨ (σ i : ℕ) = k + 1 by omega) with h | h
    · exact Or.inl (σ.injective (Fin.ext (by rw [h, hσp])))
    · exact Or.inr (σ.injective (Fin.ext (by rw [h, hσq])))
  set Fib := ((G \ affineSeed a b).filter
      (fun e => k ≤ (σ e.1 : ℕ) ∧ (σ e.1 : ℕ) < k + 2)).filter
      (fun e => e.2.filter (fun m => (σ m : ℕ) < k) = y) with hFib
  have hmem : ∀ e ∈ Fib, e ∈ G ∧ e ∉ affineSeed a b ∧ e.1 ∉ e.2 ∧ (e.1 = p ∨ e.1 = q) ∧
      e.2.filter (fun m => (σ m : ℕ) < k) = y := by
    intro e he
    simp only [hFib, mem_filter, mem_sdiff] at he
    obtain ⟨⟨⟨hG, hS⟩, h1, h2⟩, hy⟩ := he
    exact ⟨hG, hS, mem_cubeEdges.1 (hGQ hG), hdir e.1 h1 h2, hy⟩
  have hzero : ∀ e ∈ Fib, ∀ l, k + 1 ≤ (σ l : ℕ) →
      b l + linForm (a l) ((e.2.erase p).erase q) = 0 := by
    intro e he l hl
    obtain ⟨hG, hS, hi, hpq'', -⟩ := hmem e he
    have hle : σ e.1 ≤ σ l := by
      rw [Fin.le_def]; rcases hpq'' with h | h <;> rw [h] <;> omega
    rw [linForm_erase_of_not_lt hσ (by rw [Fin.lt_def]; omega),
      linForm_erase_of_not_lt hσ (by rw [Fin.lt_def]; omega)]
    exact forall_eq_zero_of_nonseed hσ hSG hsf hG hi hS l hle
  rcases Fib.eq_empty_or_nonempty with h | ⟨e0, he0⟩
  · rw [h, card_empty]; omega
  have hz : ∀ e ∈ Fib, (e.2.erase p).erase q = (e0.2.erase p).erase q := by
    intro e he
    refine eq_of_forall_eq_zero hσ b (k + 1) (hzero e he) (hzero e0 he0) fun j hj => ?_
    simp only [mem_erase]
    by_cases hjk : (σ j : ℕ) < k
    · have hjp : j ≠ p := by rintro rfl; omega
      have hjq : j ≠ q := by rintro rfl; omega
      have h1 : j ∈ e.2 ↔ j ∈ y := by rw [← (hmem e he).2.2.2.2, mem_filter]; simp [hjk]
      have h2 : j ∈ e0.2 ↔ j ∈ y := by rw [← (hmem e0 he0).2.2.2.2, mem_filter]; simp [hjk]
      simp only [ne_eq, hjp, hjq, not_false_eq_true, true_and]
      rw [h1, h2]
    · rcases hdir j (by omega) (by omega) with rfl | rfl <;> simp
  set z0 := (e0.2.erase p).erase q with hz0
  have hpz : p ∉ z0 := fun h => (mem_erase.1 (mem_of_mem_erase h)).1 rfl
  have hqz : q ∉ z0 := notMem_erase q _
  have hsq : ∀ e ∈ Fib,
      e = (p, z0) ∨ e = (q, z0) ∨ e = (q, insert p z0) ∨ e = (p, insert q z0) := by
    intro e he
    obtain ⟨-, -, hi, hpq'', -⟩ := hmem e he
    have hze := hz e he
    obtain ⟨i, x⟩ := e
    simp only at hi hpq'' hze ⊢
    rcases hpq'' with rfl | rfl
    · rw [erase_eq_of_notMem hi] at hze
      by_cases hqx : q ∈ x
      · right; right; right; rw [← hze, insert_erase hqx]
      · left; rw [← hze, erase_eq_of_notMem hqx]
    · have hqx : q ∉ x.erase p := fun h => hi (mem_of_mem_erase h)
      rw [erase_eq_of_notMem hqx] at hze
      by_cases hpx : p ∈ x
      · right; right; left; rw [← hze, insert_erase hpx]
      · right; left; rw [← hze, erase_eq_of_notMem hpx]
  have hFq : b p + linForm (a p) (insert q z0) = b p + linForm (a p) z0 + 1 := by
    rw [linForm_insert _ hqz, coef_eq_one hσ hpq]; ring
  have hnot : ¬ IsFullSquare G p q z0 := hsf p q z0 hpq' hpz hqz
  have hFibG : Fib ⊆ G := fun e he => (hmem e he).1
  rcases zmod2_cases (b p + linForm (a p) z0) with h0 | h1
  · have hs : (p, insert q z0) ∈ affineSeed a b := by
      refine mem_affineSeed.2 ⟨?_, by rw [hFq, h0, zero_add]⟩
      rw [mem_insert, not_or]; exact ⟨hpq', hpz⟩
    refine card_le_two_of_forall (A := (p, z0)) (B := (q, z0)) (C := (q, insert p z0)) ?_
      hFibG ?_
    · intro e he
      rcases hsq e he with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd (by rw [h]; exact hs) (hmem e he).2.1
    · rintro ⟨hA, hB, hC⟩; exact hnot ⟨hA, hB, hC, hSG hs⟩
  · have hs : (p, z0) ∈ affineSeed a b := mem_affineSeed.2 ⟨hpz, h1⟩
    refine card_le_two_of_forall (A := (q, z0)) (B := (q, insert p z0)) (C := (p, insert q z0))
      ?_ hFibG ?_
    · intro e he
      rcases hsq e he with h | h | h | h
      · exact absurd (by rw [h]; exact hs) (hmem e he).2.1
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro ⟨hA, hB, hC⟩; exact hnot ⟨hSG hs, hA, hB, hC⟩

/-- **Pair bound.** At most `2^(k+1)` non-seed edges of `G` lie on the levels `k, k+1`. -/
theorem pair_card_le (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0)
    (hSG : affineSeed a b ⊆ G) (hGQ : G ⊆ cubeEdges n) (hsf : SquareFree G) {k : ℕ}
    (hk : k + 1 < n) :
    ((G \ affineSeed a b).filter (fun e => k ≤ (σ e.1 : ℕ) ∧ (σ e.1 : ℕ) < k + 2)).card ≤
      2 ^ (k + 1) := by
  set L := (univ : Finset (Fin n)).filter (fun m => (σ m : ℕ) < k) with hL
  calc _ ≤ 2 * L.powerset.card :=
        card_le_mul_card_image_of_maps_to (f := fun e => e.2.filter (fun m => (σ m : ℕ) < k))
          (fun e _ => mem_powerset.2 fun m hm => by
            rw [mem_filter] at hm; rw [hL, mem_filter]; exact ⟨mem_univ m, hm.2⟩) 2
          (fun y _ => pair_fiber_card_le hσ hSG hGQ hsf hk y)
    _ = 2 ^ (k + 1) := by
        rw [card_powerset, hL, card_filter_level_lt σ (by omega), pow_succ, mul_comm]

/-- **Bottom level.** At most one non-seed edge of `G` lies on level `0`. -/
theorem bottom_card_le (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0)
    (hSG : affineSeed a b ⊆ G) (hGQ : G ⊆ cubeEdges n) (hsf : SquareFree G) :
    ((G \ affineSeed a b).filter (fun e => (σ e.1 : ℕ) < 1)).card ≤ 1 := by
  rw [card_le_one]
  rintro ⟨i, x⟩ he ⟨i', x'⟩ he'
  simp only [mem_filter, mem_sdiff] at he he'
  obtain ⟨⟨hG, hS⟩, h0⟩ := he
  obtain ⟨⟨hG', hS'⟩, h0'⟩ := he'
  have hi := mem_cubeEdges.1 (hGQ hG)
  have hi' := mem_cubeEdges.1 (hGQ hG')
  have hii : i = i' := σ.injective (Fin.ext (by omega))
  subst hii
  have hlow : ∀ l, 0 ≤ (σ l : ℕ) → σ i ≤ σ l := fun l _ => by rw [Fin.le_def]; omega
  rw [eq_of_forall_eq_zero hσ b 0
    (fun l hl => forall_eq_zero_of_nonseed hσ hSG hsf hG hi hS l (hlow l hl))
    (fun l hl => forall_eq_zero_of_nonseed hσ hSG hsf hG' hi' hS' l (hlow l hl))
    (fun j hj => by
      have hji : j = i := σ.injective (Fin.ext (by simp only at hi; omega))
      subst hji; exact iff_of_false hi hi')]

/-- **Non-seed edges.** A square-free `G ⊇ S(a, b)` has at most `⌊2^(n+1)/3⌋` non-seed edges. -/
theorem nonseed_card_le (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0)
    (hSG : affineSeed a b ⊆ G) (hGQ : G ⊆ cubeEdges n) (hsf : SquareFree G) :
    (G \ affineSeed a b).card ≤ 2 ^ (n + 1) / 3 := by
  have hN : (G \ affineSeed a b).card =
      ((G \ affineSeed a b).filter (fun e => (σ e.1 : ℕ) < n)).card := by
    rw [filter_true_of_mem fun e _ => (σ e.1).isLt]
  rw [hN]
  refine pair_induction_le
    (fun k => ((G \ affineSeed a b).filter (fun e => (σ e.1 : ℕ) < k)).card) n
    (by simp) (bottom_card_le hσ hSG hGQ hsf) (fun k hk => ?_) n le_rfl
  rw [card_filter_lt_add_two σ]
  have := pair_card_le hσ hSG hGQ hsf (k := k) (by omega)
  omega

/-- **Upper bound.** Every square-free `G` with `S(a, b) ⊆ G ⊆ Q_n` has at most
`(n − 1) 2^(n-2) + ⌊2^(n+1)/3⌋` edges. -/
theorem card_le (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0) (hn : 2 ≤ n)
    (hSG : affineSeed a b ⊆ G) (hGQ : G ⊆ cubeEdges n) (hsf : SquareFree G) :
    G.card ≤ (n - 1) * 2 ^ (n - 2) + 2 ^ (n + 1) / 3 := by
  set t := σ.symm ⟨n - 1, by omega⟩ with ht'
  have ht : (σ t : ℕ) = n - 1 := by rw [ht', Equiv.apply_symm_apply]
  have htop : ∀ x : Finset (Fin n), linForm (a t) x = 0 := fun x =>
    linForm_eq_zero hσ fun m _ => by have := (σ m).isLt; rw [Fin.lt_def, ht]; omega
  rw [← card_sdiff_add_card_eq_card hSG, card_affineSeed hσ hn b ht]
  split_ifs with hb
  · have hN : G \ affineSeed a b = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro ⟨i, x⟩ hix
      rw [mem_sdiff] at hix
      have hi : i ∉ x := mem_cubeEdges.1 (hGQ hix.1)
      by_cases hit : i = t
      · rw [hit] at hix hi
        exact hix.2 (mem_affineSeed.2 ⟨hi, by rw [htop, hb, add_zero]⟩)
      · have hlt : σ i < σ t := by
          have h1 := (σ i).isLt
          have h2 : (σ i : ℕ) ≠ σ t := fun h => hit (σ.injective (Fin.ext h))
          rw [Fin.lt_def]; omega
        have := seed_blocks hσ hSG hsf hix.1 hi hix.2 hlt
        rw [htop, hb, add_zero] at this
        exact absurd this (by decide)
    rw [hN, card_empty]
    have h4 : 2 ^ (n + 1) = 4 * 2 ^ (n - 1) := by
      rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; ring
    have : 2 ^ (n - 1) ≤ 2 ^ (n + 1) / 3 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
    omega
  · have := nonseed_card_le hσ hSG hGQ hsf
    omega

end Upper

/-! ### The construction -/

/-- The edges added to `S(a, 0)` in the optimal extension. An edge `(l, y)` is added when every
bit of `y` lies below `l` and, on a level `u ≡ n - 1 (mod 2)`, `y` contains the direction one level
below `l` or `|y|` is even, while on the other levels `|y|` is odd. -/
def addedEdges (σ : Fin n ≃ Fin n) : Finset (Fin n × Finset (Fin n)) :=
  (cubeEdges n).filter fun e => (∀ m ∈ e.2, σ m < σ e.1) ∧
    if (σ e.1 : ℕ) % 2 = (n - 1) % 2 then
      (∃ m ∈ e.2, (σ m : ℕ) + 1 = σ e.1) ∨ e.2.card % 2 = 0
    else e.2.card % 2 = 1

/-- Membership in `addedEdges σ`. -/
theorem mem_addedEdges {l : Fin n} {y : Finset (Fin n)} :
    (l, y) ∈ addedEdges σ ↔ l ∉ y ∧ (∀ m ∈ y, σ m < σ l) ∧
      if (σ l : ℕ) % 2 = (n - 1) % 2 then (∃ m ∈ y, (σ m : ℕ) + 1 = σ l) ∨ y.card % 2 = 0
      else y.card % 2 = 1 := by
  rw [addedEdges, mem_filter, mem_cubeEdges]

/-- The added edges are not seed edges: `f_l(y) = 0` whenever every bit of `y` lies below `l`. -/
theorem disjoint_seed_added (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0) :
    Disjoint (affineSeed a 0) (addedEdges σ) := by
  rw [disjoint_left]
  rintro ⟨l, y⟩ hS hA
  rw [mem_affineSeed] at hS
  rw [mem_addedEdges] at hA
  rw [linForm_eq_zero hσ fun m hm => not_lt_of_gt (hA.2.1 m hm)] at hS
  exact absurd hS.2 (by simp)

/-- **The extension is square-free.** -/
theorem squareFree_seed_union (hσ : ∀ i j, a i j = if σ i < σ j then 1 else 0) :
    SquareFree (affineSeed a 0 ∪ addedEdges σ) := by
  suffices h : ∀ i j z, σ i < σ j → i ∉ z → j ∉ z →
      ¬ IsFullSquare (affineSeed a 0 ∪ addedEdges σ) i j z by
    intro i j z hij hi hj hsq
    rcases lt_or_gt_of_ne (fun h => hij (σ.injective h)) with h' | h'
    · exact h i j z h' hi hj hsq
    · exact h j i z h' hj hi ⟨hsq.2.1, hsq.1, hsq.2.2.2, hsq.2.2.1⟩
  intro i j z hij hi hj ⟨h1, h2, h3, h4⟩
  rw [mem_union] at h1 h2 h3 h4
  have h4S : (i, insert j z) ∈ affineSeed a 0 := by
    rcases h4 with h | h
    · exact h
    · exact absurd ((mem_addedEdges.1 h).2.1 j (mem_insert_self j z)) (not_lt_of_gt hij)
  have hFz : linForm (a i) z = 0 := by
    have := (mem_affineSeed.1 h4S).2
    rw [linForm_insert _ hj, coef_eq_one hσ hij, Pi.zero_apply, zero_add] at this
    linear_combination this
  have h1A : (i, z) ∈ addedEdges σ := by
    rcases h1 with h | h
    · exact absurd (mem_affineSeed.1 h).2 (by rw [hFz]; simp)
    · exact h
  obtain ⟨-, hzb, c1⟩ := mem_addedEdges.1 h1A
  have hjz : linForm (a j) z = 0 :=
    linForm_eq_zero hσ fun m hm => not_lt_of_gt ((hzb m hm).trans hij)
  have hjiz : linForm (a j) (insert i z) = 0 := by
    rw [linForm_insert _ hi, hjz, coef_eq_zero hσ (not_lt_of_gt hij), add_zero]
  have h2A : (j, z) ∈ addedEdges σ := by
    rcases h2 with h | h
    · exact absurd (mem_affineSeed.1 h).2 (by rw [hjz]; simp)
    · exact h
  have h3A : (j, insert i z) ∈ addedEdges σ := by
    rcases h3 with h | h
    · exact absurd (mem_affineSeed.1 h).2 (by rw [hjiz]; simp)
    · exact h
  obtain ⟨-, -, c2⟩ := mem_addedEdges.1 h2A
  obtain ⟨-, -, c3⟩ := mem_addedEdges.1 h3A
  have hnz : ∀ m ∈ z, (σ m : ℕ) + 1 ≠ σ j := by
    intro m hm h
    have h' := hzb m hm
    rw [Fin.lt_def] at h' hij
    omega
  rw [card_insert_of_notMem hi] at c3
  rw [Fin.lt_def] at hij
  split_ifs at c2 c3 with hu
  · have hz0 : z.card % 2 = 0 := c2.resolve_left fun ⟨m, hm, h⟩ => hnz m hm h
    have hvi : (σ i : ℕ) + 1 = σ j := by
      rcases c3 with ⟨m, hm, h⟩ | h
      · rcases mem_insert.1 hm with rfl | hm
        · exact h
        · exact absurd h (hnz m hm)
      · omega
    split_ifs at c1 with hv
    · omega
    · omega
  · omega

/-- On a pair of levels `k, k+1` with `k ≡ n (mod 2)`, the construction adds `2^(k+1)` edges:
for each `y` below level `k`, the edge `(q, insert p y)` and one of `(p, y)`, `(q, y)`. -/
theorem pair_card_ge (σ : Fin n ≃ Fin n) {k : ℕ} (hkn : k % 2 = n % 2) (hk : k + 2 ≤ n) :
    2 ^ (k + 1) ≤
      ((addedEdges σ).filter (fun e => k ≤ (σ e.1 : ℕ) ∧ (σ e.1 : ℕ) < k + 2)).card := by
  set p := σ.symm ⟨k, by omega⟩ with hp
  set q := σ.symm ⟨k + 1, by omega⟩ with hq
  have hσp : (σ p : ℕ) = k := by rw [hp, Equiv.apply_symm_apply]
  have hσq : (σ q : ℕ) = k + 1 := by rw [hq, Equiv.apply_symm_apply]
  have hpq' : p ≠ q := by rintro h; rw [h] at hσp; omega
  set L := (univ : Finset (Fin n)).filter (fun m => (σ m : ℕ) < k) with hL
  have hbelow : ∀ y ∈ L.powerset, ∀ m ∈ y, (σ m : ℕ) < k := fun y hy m hm => by
    have := mem_powerset.1 hy hm; rw [hL, mem_filter] at this; exact this.2
  have hcard : (L.powerset ×ˢ (univ : Finset Bool)).card = 2 ^ (k + 1) := by
    rw [card_product, card_powerset, hL, card_filter_level_lt σ (by omega), card_univ,
      Fintype.card_bool, pow_succ]
  rw [← hcard]
  refine card_le_card_of_injOn (fun yb : Finset (Fin n) × Bool =>
    if yb.2 then (q, insert p yb.1) else if yb.1.card % 2 = 1 then (p, yb.1) else (q, yb.1))
    ?_ ?_
  · rintro ⟨y, bb⟩ hyb
    rw [mem_coe, mem_product] at hyb
    have hy := hbelow y hyb.1
    have hpy : p ∉ y := fun h => by have := hy p h; omega
    have hqy : q ∉ y := fun h => by have := hy q h; omega
    rw [mem_coe, mem_filter]
    cases bb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hodd
      · refine ⟨mem_addedEdges.2 ⟨hpy, fun m hm => ?_, ?_⟩, ?_⟩
        · rw [Fin.lt_def, hσp]; exact hy m hm
        · rw [ite_eq_right (by omega)]; exact hodd
        · dsimp only; omega
      · refine ⟨mem_addedEdges.2 ⟨hqy, fun m hm => ?_, ?_⟩, ?_⟩
        · rw [Fin.lt_def, hσq]; have := hy m hm; omega
        · rw [ite_eq_left (by omega)]; right; omega
        · dsimp only; omega
    · simp only [↓reduceIte]
      refine ⟨mem_addedEdges.2 ⟨?_, fun m hm => ?_, ?_⟩, ?_⟩
      · rw [mem_insert, not_or]; exact ⟨hpq'.symm, hqy⟩
      · rw [Fin.lt_def, hσq]
        rcases mem_insert.1 hm with rfl | hm
        · omega
        · have := hy m hm; omega
      · rw [ite_eq_left (by omega)]; left; exact ⟨p, mem_insert_self p y, by omega⟩
      · omega
  · refine Set.LeftInvOn.injOn (f₁' := fun e => (e.2.erase p, decide (p ∈ e.2))) ?_
    rintro ⟨y, bb⟩ hyb
    rw [mem_coe, mem_product] at hyb
    have hy := hbelow y hyb.1
    have hpy : p ∉ y := fun h => by have := hy p h; omega
    cases bb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [hpy]
    · simp [erase_insert hpy]

/-- For odd `n` the construction adds the edge `(r, ∅)` on level `0`. -/
theorem bottom_card_ge (σ : Fin n ≃ Fin n) (hn : n % 2 = 1) :
    1 ≤ ((addedEdges σ).filter (fun e => (σ e.1 : ℕ) < 1)).card := by
  have hn0 : 0 < n := by omega
  set r := σ.symm ⟨0, hn0⟩ with hr
  have hσr : (σ r : ℕ) = 0 := by rw [hr, Equiv.apply_symm_apply]
  refine card_pos.2 ⟨(r, ∅), mem_filter.2 ⟨mem_addedEdges.2 ⟨notMem_empty r, by simp, ?_⟩,
    by simp [hσr]⟩⟩
  rw [ite_eq_left (by omega)]; right; simp

/-- The construction adds at least `⌊2^(n+1)/3⌋` edges. -/
theorem card_addedEdges_ge (σ : Fin n ≃ Fin n) : 2 ^ (n + 1) / 3 ≤ (addedEdges σ).card := by
  have hE : (addedEdges σ).card =
      ((addedEdges σ).filter (fun e => (σ e.1 : ℕ) < n)).card := by
    rw [filter_true_of_mem fun e _ => (σ e.1).isLt]
  rw [hE]
  refine pair_induction_ge (fun k => ((addedEdges σ).filter (fun e => (σ e.1 : ℕ) < k)).card) n
    (bottom_card_ge σ) (fun k hkn hk => ?_) n le_rfl rfl
  rw [card_filter_lt_add_two σ]
  have := pair_card_ge σ hkn hk
  omega

end TransitiveExact

open TransitiveExact in
/-- **PROOF.md, Theorem 2** (exact extension optimum for the transitive seed), proved: for a
transitive tournament the largest square-free supergraph of `S(a, b)` in `Q_n`, over all affine
constants `b`, has exactly `(n − 1) 2^(n-2) + ⌊2^(n+1)/3⌋` edges (`n ≥ 2`). -/
theorem transitive_exact : Theorem2 := by
  intro n hn a ⟨σ, hσ⟩
  have hGQ : affineSeed a 0 ∪ addedEdges σ ⊆ cubeEdges n :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  refine ⟨⟨0, affineSeed a 0 ∪ addedEdges σ, subset_union_left, hGQ,
    squareFree_seed_union hσ, ?_⟩, ?_⟩
  · refine le_antisymm (card_le hσ hn subset_union_left hGQ (squareFree_seed_union hσ)) ?_
    set t := σ.symm ⟨n - 1, by omega⟩ with ht'
    have ht : (σ t : ℕ) = n - 1 := by rw [ht', Equiv.apply_symm_apply]
    rw [card_union_eq_card_add_card.2 (disjoint_seed_added hσ), card_affineSeed hσ hn 0 ht,
      ite_eq_right (by simp), add_zero]
    have := card_addedEdges_ge σ
    omega
  · rintro c ⟨b, G, hSG, hGQ', hsf, rfl⟩
    exact card_le hσ hn hSG hGQ' hsf

end MathProofs.Erdos86.Barriers

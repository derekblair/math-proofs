import MathProofs.DyadicRank.Correction

/-! Inclusion and exclusion for closed walks of any length `k`. On a loopless
host a closed walk has no equal neighbors, so its kernel is a loopless
partition of the `k` positions. A list of shapes gives one equation list per
orbit of these partitions under rotation and reflection, with an integer
weight. `table` compares the signed orbit sum of the kernel tests with `2k`
times injectivity on the canonical labelings, whose entries are the least
positions of their blocks. `pattern_eq` extends a decided table to every
labeling, and `labeled_eq` turns it into an exact count of labeled `k`-cycles
by restricted walk sums. -/
noncomputable section
namespace DyadicRank.CycleKernel
open Finset Matrix

section
variable (k : ℕ) [NeZero k]

/-- The positions of a closed walk. -/
def idx : List (ZMod k) := (List.range k).map Nat.cast

/-- Rotations `i ↦ j+i` and reflections `i ↦ j-i`. -/
def motions : List (ZMod k × Bool) := (idx k).map (·, false) ++ (idx k).map (·, true)

/-- Orbit representatives as equations between positions, each with an integer weight. -/
abbrev Shapes := List (ℤ × List (ZMod k × ZMod k))

end

variable {k : ℕ} [NeZero k]

theorem mem_idx (i : ZMod k) : i ∈ idx k := by
  simp only [idx, List.mem_map, List.mem_range]
  exact ⟨i.val, ZMod.val_lt i, ZMod.natCast_zmod_val i⟩

omit [NeZero k] in
theorem motions_length : (motions k).length = 2 * k := by
  simp only [motions, idx, List.length_append, List.length_map, List.length_range]
  ring

section
variable {α : Type} [DecidableEq α]

/-- All the listed equations between positions hold. -/
def holds (x : ZMod k → α) (cs : List (ZMod k × ZMod k)) : Bool :=
  cs.all fun c => x c.1 = x c.2

/-- The signed sum of kernel tests over all motions and shapes. -/
def pattern (S : Shapes k) (x : ZMod k → α) : ℤ :=
  ((motions k).map fun g => (S.map fun s =>
    if holds (x ∘ Necklace.turn g) s.2 then s.1 else 0).sum).sum

/-- Neighboring positions carry different values. -/
def loopless (x : ZMod k → α) : Bool := (idx k).all fun i => x i ≠ x (i+1)

/-- All positions carry different values. -/
def distinct (x : ZMod k → α) : Bool :=
  (idx k).all fun i => (idx k).all fun j => x i = x j → i = j

theorem loopless_iff (x : ZMod k → α) : loopless x = true ↔ ∀ i, x i ≠ x (i+1) := by
  simp [loopless, mem_idx]

theorem distinct_iff (x : ZMod k → α) : distinct x = true ↔ Function.Injective x := by
  simp only [distinct, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h a b => h a (mem_idx a) b (mem_idx b), fun h a _ b _ => @h a b⟩

end

/-- Lists in which every entry is the least position holding the same entry: the entry
at position n is n itself or an earlier entry that equals its own position. -/
def canon : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (canon n).flatMap fun l =>
      ((List.range (n+1)).filter fun v => v == n || l.getD v 0 == v).map fun v => l ++ [v]

theorem mem_canon : ∀ {n : ℕ} {l : List ℕ}, l.length = n →
    (∀ i (h : i < l.length), l[i] ≤ i ∧ l.getD l[i] 0 = l[i]) → l ∈ canon n
  | 0, l, hl, _ => by
    rw [List.eq_nil_of_length_eq_zero hl]
    exact List.mem_singleton_self _
  | n+1, l, hl, hs => by
    have hp : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hd : l.dropLast.length = n := by simp [hl]
    have ht : ∀ i (h : i < l.dropLast.length), l.dropLast[i] = l[i]'(by simp at h; omega) :=
      fun i h => List.getElem_dropLast ..
    have hg : ∀ j, j < n → l.dropLast.getD j 0 = l.getD j 0 := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact ht j (by omega)
    simp only [canon, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    refine ⟨l.dropLast, mem_canon hd fun i h => ?_, l.getLast hp, ⟨?_, ?_⟩,
      List.dropLast_append_getLast hp⟩
    · rw [ht i h]
      have hi : i < l.length := by omega
      obtain ⟨h1, h2⟩ := hs i hi
      exact ⟨h1, (hg _ (by omega)).trans h2⟩
    · have := (hs (l.length - 1) (by omega)).1
      rw [List.getLast_eq_getElem]
      omega
    · obtain ⟨h1, h2⟩ := hs (l.length - 1) (by omega)
      rw [List.getLast_eq_getElem]
      by_cases hv : l[l.length - 1] = n
      · simp [hv]
      · rw [hg _ (by omega), h2]
        simp

/-- Read a list as a labeling of the positions. -/
def ofList (l : List ℕ) : ZMod k → Fin k :=
  fun i => ⟨l.getD i.val 0 % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- The list of least positions of a labeling. -/
def firsts (y : ZMod k → Fin k) : List ℕ := (List.range k).map fun j : ℕ => (y (j : ZMod k) : ℕ)

theorem firsts_getD (y : ZMod k → Fin k) (i : ZMod k) : (firsts y).getD i.val 0 = y i := by
  have h := ZMod.val_lt i
  simp [firsts, h]

theorem ofList_firsts (y : ZMod k → Fin k) : ofList (firsts y) = y := by
  funext i
  apply Fin.ext
  simp only [ofList, firsts_getD]
  exact Nat.mod_eq_of_lt (y i).isLt

theorem canon_mem (y : ZMod k → Fin k) (hy : ∀ i : ZMod k, (y i : ℕ) ≤ i.val)
    (hf : ∀ i : ZMod k, y ((y i : ℕ) : ZMod k) = y i) : firsts y ∈ canon k := by
  apply mem_canon (by simp [firsts])
  intro i h
  have hi : i < k := by simpa [firsts] using h
  have hv : ((i : ZMod k)).val = i := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  have he : (firsts y)[i] = (y (i : ZMod k) : ℕ) := by simp [firsts]
  rw [he]
  refine ⟨?_, ?_⟩
  · have := hy (i : ZMod k)
    rwa [hv] at this
  have hw : (((y (i : ZMod k) : ℕ) : ZMod k)).val = (y (i : ZMod k) : ℕ) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (y _).isLt]
  rw [← hw, firsts_getD, hf, hw]

/-- The kernel identity for one labeling. -/
def check (S : Shapes k) (y : ZMod k → Fin k) : Bool :=
  !loopless y || pattern S y == if distinct y then 2 * (k : ℤ) else 0

/-- The kernel identity on every canonical labeling, decided per list of shapes. -/
def table (S : Shapes k) : Bool := (canon k).all fun l => check S (ofList l)

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [NeZero k] in
theorem holds_congr {x : ZMod k → α} {y : ZMod k → β} (h : ∀ i j, x i = x j ↔ y i = y j)
    (cs : List (ZMod k × ZMod k)) : holds x cs = holds y cs := by
  unfold holds
  congr 1
  funext c
  exact decide_eq_decide.mpr (h _ _)

omit [NeZero k] in
theorem congr_eq (S : Shapes k) {x : ZMod k → α} {y : ZMod k → β}
    (h : ∀ i j, x i = x j ↔ y i = y j) :
    pattern S x = pattern S y ∧ loopless x = loopless y ∧ distinct x = distinct y := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pattern
    congr 1
    apply List.map_congr_left
    intro g _
    congr 1
    apply List.map_congr_left
    intro s _
    rw [holds_congr (x := x ∘ Necklace.turn g) (y := y ∘ Necklace.turn g) (fun i j => h _ _)]
  all_goals simp only [loopless, distinct, ne_eq, h]

/-- The least position with the same value. -/
def label (x : ZMod k → α) (i : ZMod k) : Fin k :=
  ⟨Nat.find (⟨i.val, by rw [ZMod.natCast_zmod_val]⟩ : ∃ n : ℕ, x n = x i),
    lt_of_le_of_lt (Nat.find_min' _ (by rw [ZMod.natCast_zmod_val])) (ZMod.val_lt i)⟩

theorem label_spec (x : ZMod k → α) (i : ZMod k) : x ((label x i : ℕ) : ZMod k) = x i :=
  Nat.find_spec (p := fun n : ℕ => x n = x i) _

theorem label_le (x : ZMod k → α) (i : ZMod k) : (label x i : ℕ) ≤ i.val :=
  Nat.find_min' (p := fun n : ℕ => x n = x i) _ (by rw [ZMod.natCast_zmod_val])

theorem label_eq (x : ZMod k → α) (i j : ZMod k) : x i = x j ↔ label x i = label x j := by
  constructor
  · intro h
    apply Fin.ext
    apply le_antisymm
    · exact Nat.find_min' (p := fun n : ℕ => x n = x i) _ ((label_spec x j).trans h.symm)
    · exact Nat.find_min' (p := fun n : ℕ => x n = x j) _ ((label_spec x i).trans h)
  · intro h
    rw [← label_spec x i, ← label_spec x j, h]

theorem label_fix (x : ZMod k → α) (i : ZMod k) :
    label x ((label x i : ℕ) : ZMod k) = label x i :=
  (label_eq x _ _).mp (label_spec x i)

/-- A decided table gives the kernel identity for every walk without equal neighbors. -/
theorem pattern_eq (S : Shapes k) (hS : table S = true) (x : ZMod k → α)
    (hx : ∀ i, x i ≠ x (i+1)) :
    pattern S x = if Function.Injective x then 2 * (k : ℤ) else 0 := by
  obtain ⟨hp, hl, hd⟩ := congr_eq S (label_eq x)
  have ht := List.all_eq_true.mp hS _ (canon_mem (label x) (label_le x) (label_fix x))
  rw [ofList_firsts, check, ← hl, (loopless_iff x).mpr hx, ← hp, ← hd] at ht
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at ht
  rw [ht]
  exact if_congr (distinct_iff x) rfl rfl

end

/-- The inverse of a rotation or reflection. -/
def back (g : ZMod k × Bool) : ZMod k × Bool := if g.2 then g else (-g.1, false)

omit [NeZero k] in
theorem back_turn (g : ZMod k × Bool) (i : ZMod k) :
    Necklace.turn (back g) (Necklace.turn g i) = i := by
  obtain ⟨j, s⟩ := g
  cases s <;> simp [back, Necklace.turn]

omit [NeZero k] in
theorem turn_back (g : ZMod k × Bool) (i : ZMod k) :
    Necklace.turn g (Necklace.turn (back g) i) = i := by
  obtain ⟨j, s⟩ := g
  cases s <;> simp [back, Necklace.turn]

section
variable {V : Type}

/-- Relabel a closed walk by a rotation or reflection. -/
def relabel (g : ZMod k × Bool) : (ZMod k → V) ≃ (ZMod k → V) where
  toFun x := x ∘ Necklace.turn g
  invFun y := y ∘ Necklace.turn (back g)
  left_inv x := by funext i; simp [turn_back]
  right_inv y := by funext i; simp [back_turn]

/-- The weight of a closed walk. -/
def walk (A : Mat V) (x : ZMod k → V) : ℚ := ∏ i, A (x i) (x (i+1))

theorem walk_turn (A : Mat V) (hA : ∀ a b, A b a = A a b) (x : ZMod k → V)
    (g : ZMod k × Bool) : walk A (relabel g x) = walk A x := by
  obtain ⟨j, s⟩ := g
  cases s
  · refine Fintype.prod_equiv (Equiv.addLeft j) _ _ (fun i => ?_)
    simp [relabel, Necklace.turn, add_assoc]
  · refine Fintype.prod_equiv (Equiv.subLeft (j-1)) _ _ (fun i => ?_)
    simp only [relabel, Equiv.coe_fn_mk, Function.comp_apply, Necklace.turn, ↓reduceIte,
      Equiv.subLeft_apply]
    rw [show j - (i+1) = j - 1 - i by ring, show j - 1 - i + 1 = j - i by ring]
    exact hA _ _

variable [Fintype V]

theorem sum_list {β : Type} (L : List β) (φ : (ZMod k → V) → β → ℚ) :
    ∑ x, (L.map (φ x)).sum = (L.map fun b => ∑ x, φ x b).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

variable [DecidableEq V]

/-- The walk sum restricted by a list of equations between positions. -/
def hom (A : Mat V) (cs : List (ZMod k × ZMod k)) : ℚ :=
  ∑ x : ZMod k → V, if holds x cs then walk A x else 0

theorem motion_sum (A : Mat V) (hA : ∀ a b, A b a = A a b) (cs : List (ZMod k × ZMod k))
    (g : ZMod k × Bool) :
    ∑ x : ZMod k → V, (if holds (x ∘ Necklace.turn g) cs then walk A x else 0) = hom A cs :=
  Fintype.sum_equiv (relabel g) _ _ fun x => by
    rw [walk_turn A hA]
    rfl

theorem pattern_sum (S : Shapes k) (A : Mat V) (hA : ∀ a b, A b a = A a b) :
    ∑ x : ZMod k → V, walk A x * pattern S x =
      2 * k * (S.map fun s => (s.1 : ℚ) * hom A s.2).sum := by
  have hx : ∀ x : ZMod k → V, walk A x * pattern S x =
      ((motions k).map fun g => (S.map fun s =>
        (s.1 : ℚ) * if holds (x ∘ Necklace.turn g) s.2 then walk A x else 0).sum).sum := by
    intro x
    rw [pattern, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro g _
    rw [Function.comp_apply, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply]
    split_ifs <;> simp [mul_comm]
  simp only [hx, sum_list, ← mul_sum, motion_sum A hA]
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, motions_length]
  push_cast
  ring

/-- The labeled cycles are the injective closed walks. -/
theorem labeled_sum (N : V → List V) :
    ((Necklace.labeled k N).card : ℚ) =
      ∑ x : ZMod k → V, if Function.Injective x then walk (Four.adjacency N) x else 0 := by
  have he : ((Necklace.labeled k N).card : ℚ) =
      ∑ x, if x ∈ Necklace.labeled k N then (1:ℚ) else 0 := by simp
  rw [he]
  apply sum_congr rfl
  intro x _
  simp only [Necklace.labeled_iff, walk, Four.adjacency, adj, of_apply, List.mem_toFinset,
    prod_boole, mem_univ, true_implies]
  by_cases hi : Function.Injective x <;> simp [hi]

omit [Fintype V] in
theorem scaled (S : Shapes k) (hS : table S = true) (N : V → List V) (hn : ∀ a, a ∉ N a)
    (x : ZMod k → V) :
    2 * k * (if Function.Injective x then walk (Four.adjacency N) x else 0) =
      walk (Four.adjacency N) x * pattern S x := by
  by_cases hw : walk (Four.adjacency N) x = 0
  · simp [hw]
  have hx : ∀ i, x i ≠ x (i+1) := by
    intro i e
    have h := (prod_ne_zero_iff.mp hw) i (mem_univ _)
    simp only [Four.adjacency, adj, of_apply, List.mem_toFinset, e] at h
    exact h (ite_eq_right (hn _))
  rw [pattern_eq S hS x hx]
  split_ifs <;> push_cast <;> ring

/-- With a decided table, the labeled cycle count is the signed sum of the restricted
walk sums over the shapes. -/
theorem labeled_eq (S : Shapes k) (hS : table S = true) (N : V → List V) (hn : ∀ a, a ∉ N a)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    ((Necklace.labeled k N).card : ℚ) =
      (S.map fun s => (s.1 : ℚ) * hom (Four.adjacency N) s.2).sum := by
  have hA : ∀ a b, Four.adjacency N b a = Four.adjacency N a b := by
    intro a b
    simp only [Four.adjacency, adj, of_apply, List.mem_toFinset, hs a b]
  have h := pattern_sum S (Four.adjacency N) hA
  simp only [← scaled S hS N hn, ← mul_sum, ← labeled_sum] at h
  have hk : (2 * k : ℚ) ≠ 0 := by
    have := NeZero.pos k
    positivity
  exact mul_left_cancel₀ hk h

end

/-! Matrix powers and degrees as nested sums. -/
section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Row sums. -/
def deg (A : Mat V) (a : V) : ℚ := ∑ b, A a b

theorem pow_two_apply (A : Mat V) (a b : V) : (A^2) a b = ∑ c, A a c * A c b := by
  rw [pow_two, mul_apply]

theorem pow_three_apply (A : Mat V) (a b : V) :
    (A^3) a b = ∑ c, ∑ d, A a c * (A c d * A d b) := by
  rw [pow_succ', pow_two]
  simp only [mul_apply, mul_sum]

theorem pow_four_apply (A : Mat V) (a b : V) :
    (A^4) a b = ∑ c, ∑ d, ∑ e, A a c * (A c d * (A d e * A e b)) := by
  rw [pow_succ', mul_apply]
  simp only [pow_three_apply, mul_sum]

theorem trace_three (A : Mat V) : trace (A^3) = ∑ a, ∑ b, ∑ c, A a b * (A b c * A c a) := by
  simp only [trace, diag_apply, pow_three_apply]

end

end DyadicRank.CycleKernel

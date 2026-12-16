import MathProofs.DyadicRank.Correction

/-! Inclusion and exclusion for closed six-walks. On a loopless host a
closed walk has no equal neighbors, so its kernel is one of 41 loopless
partitions of the hexagon. These fall into 12 orbits under rotation and
reflection. The signed orbit sum of the kernel tests equals twelve times
injectivity. A kernel decision checks this on the 720 staircase labels. -/
noncomputable section
namespace DyadicRank.Six
open Finset Matrix

def idx : List (ZMod 6) := [0,1,2,3,4,5]

theorem mem_idx : ∀ i : ZMod 6, i ∈ idx := by decide

/-- Rotations `i ↦ j+i` and reflections `i ↦ j-i`. -/
def motions : List (ZMod 6 × Bool) := idx.map (·, false) ++ idx.map (·, true)

/-- Orbit representatives as equations between positions, each with its
Möbius weight times the orbit size. -/
def shapes : List (ℤ × List (ZMod 6 × ZMod 6)) :=
  [(1, []), (-6, [(0,2)]), (-3, [(0,3)]), (6, [(0,2),(1,3)]), (3, [(0,2),(3,5)]),
   (6, [(0,2),(1,4)]), (3, [(0,3),(1,4)]), (-1, [(0,3),(1,4),(2,5)]),
   (-3, [(0,2),(1,4),(3,5)]), (4, [(0,2),(2,4)]), (-12, [(0,2),(2,4),(1,3)]),
   (4, [(0,2),(2,4),(1,3),(3,5)])]

section
variable {α : Type} [DecidableEq α]

def holds (x : ZMod 6 → α) (cs : List (ZMod 6 × ZMod 6)) : Bool :=
  cs.all fun c => x c.1 = x c.2

def pattern (x : ZMod 6 → α) : ℤ :=
  (motions.map fun g => (shapes.map fun s =>
    if holds (x ∘ Necklace.turn g) s.2 then s.1 else 0).sum).sum

def loopless (x : ZMod 6 → α) : Bool := idx.all fun i => x i ≠ x (i+1)

def distinct (x : ZMod 6 → α) : Bool := idx.all fun i => idx.all fun j => x i = x j → i = j

theorem loopless_iff (x : ZMod 6 → α) : loopless x = true ↔ ∀ i, x i ≠ x (i+1) := by
  simp [loopless, mem_idx]

theorem distinct_iff (x : ZMod 6 → α) : distinct x = true ↔ Function.Injective x := by
  simp only [distinct, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h a b => h a (mem_idx a) b (mem_idx b), fun h a _ b _ => @h a b⟩

end

def check (y : ZMod 6 → Fin 6) : Bool :=
  !loopless y || pattern y == if distinct y then 12 else 0

/-- Labels whose value at position i is at most i. -/
def stair (a : Fin 2) (b : Fin 3) (c : Fin 4) (d : Fin 5) (e : Fin 6) : ZMod 6 → Fin 6 :=
  ![0, Fin.castLE (by decide) a, Fin.castLE (by decide) b, Fin.castLE (by decide) c,
    Fin.castLE (by decide) d, e]

theorem table : ∀ (a : Fin 2) (b : Fin 3) (c : Fin 4) (d : Fin 5) (e : Fin 6),
    check (stair a b c d e) = true := by decide +kernel

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem holds_congr {x : ZMod 6 → α} {y : ZMod 6 → β} (h : ∀ i j, x i = x j ↔ y i = y j)
    (cs : List (ZMod 6 × ZMod 6)) : holds x cs = holds y cs := by
  unfold holds
  congr 1
  funext c
  exact decide_eq_decide.mpr (h _ _)

theorem congr_eq {x : ZMod 6 → α} {y : ZMod 6 → β} (h : ∀ i j, x i = x j ↔ y i = y j) :
    pattern x = pattern y ∧ loopless x = loopless y ∧ distinct x = distinct y := by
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

theorem cases_six : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide

/-- The least position with the same value. -/
def label (x : ZMod 6 → α) (i : ZMod 6) : Fin 6 :=
  ⟨Nat.find (⟨i.val, by rw [ZMod.natCast_zmod_val]⟩ : ∃ n : ℕ, x n = x i),
    lt_of_le_of_lt (Nat.find_min' _ (by rw [ZMod.natCast_zmod_val])) (ZMod.val_lt i)⟩

theorem label_spec (x : ZMod 6 → α) (i : ZMod 6) : x ((label x i : ℕ) : ZMod 6) = x i :=
  Nat.find_spec (p := fun n : ℕ => x n = x i) _

theorem label_le (x : ZMod 6 → α) (i : ZMod 6) : (label x i : ℕ) ≤ i.val :=
  Nat.find_min' (p := fun n : ℕ => x n = x i) _ (by rw [ZMod.natCast_zmod_val])

theorem label_eq (x : ZMod 6 → α) (i j : ZMod 6) : x i = x j ↔ label x i = label x j := by
  constructor
  · intro h
    apply Fin.ext
    apply le_antisymm
    · exact Nat.find_min' (p := fun n : ℕ => x n = x i) _ ((label_spec x j).trans h.symm)
    · exact Nat.find_min' (p := fun n : ℕ => x n = x j) _ ((label_spec x i).trans h)
  · intro h
    rw [← label_spec x i, ← label_spec x j, h]

theorem stair_of (y : ZMod 6 → Fin 6) (hy : ∀ i : ZMod 6, (y i : ℕ) ≤ i.val) :
    ∃ a b c d e, stair a b c d e = y := by
  have h₀ : (y 0 : ℕ) ≤ 0 := hy 0
  have h₁ : (y 1 : ℕ) ≤ 1 := hy 1
  have h₂ : (y 2 : ℕ) ≤ 2 := hy 2
  have h₃ : (y 3 : ℕ) ≤ 3 := hy 3
  have h₄ : (y 4 : ℕ) ≤ 4 := hy 4
  refine ⟨⟨y 1, by omega⟩, ⟨y 2, by omega⟩, ⟨y 3, by omega⟩, ⟨y 4, by omega⟩, y 5, ?_⟩
  funext i
  rcases cases_six i with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fin.ext (show 0 = (y 0 : ℕ) by omega)
  all_goals rfl

/-- The signed orbit sum of kernel tests on a walk without equal neighbors. -/
theorem pattern_eq (x : ZMod 6 → α) (hx : ∀ i, x i ≠ x (i+1)) :
    pattern x = if Function.Injective x then 12 else 0 := by
  obtain ⟨hp, hl, hd⟩ := congr_eq (label_eq x)
  obtain ⟨a, b, c, d, e, he⟩ := stair_of (label x) (label_le x)
  have ht := table a b c d e
  rw [he, check, ← hl, (loopless_iff x).mpr hx, ← hp, ← hd] at ht
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at ht
  rw [ht]
  exact if_congr (distinct_iff x) rfl rfl

end

/-- The inverse of a rotation or reflection. -/
def back (g : ZMod 6 × Bool) : ZMod 6 × Bool := if g.2 then g else (-g.1, false)

theorem back_turn (g : ZMod 6 × Bool) (i : ZMod 6) :
    Necklace.turn (back g) (Necklace.turn g i) = i := by
  obtain ⟨j, s⟩ := g
  cases s <;> simp [back, Necklace.turn]

theorem turn_back (g : ZMod 6 × Bool) (i : ZMod 6) :
    Necklace.turn g (Necklace.turn (back g) i) = i := by
  obtain ⟨j, s⟩ := g
  cases s <;> simp [back, Necklace.turn]

section
variable {V : Type}

/-- Relabel a closed walk by a rotation or reflection. -/
def relabel (g : ZMod 6 × Bool) : (ZMod 6 → V) ≃ (ZMod 6 → V) where
  toFun x := x ∘ Necklace.turn g
  invFun y := y ∘ Necklace.turn (back g)
  left_inv x := by funext i; simp [turn_back]
  right_inv y := by funext i; simp [back_turn]

/-- The weight of a closed six-walk. -/
def walk (A : Mat V) (x : ZMod 6 → V) : ℚ := ∏ i, A (x i) (x (i+1))

theorem walk_turn (A : Mat V) (hA : ∀ a b, A b a = A a b) (x : ZMod 6 → V)
    (g : ZMod 6 × Bool) : walk A (relabel g x) = walk A x := by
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

theorem sum_list {β : Type} (L : List β) (φ : (ZMod 6 → V) → β → ℚ) :
    ∑ x, (L.map (φ x)).sum = (L.map fun b => ∑ x, φ x b).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

variable [DecidableEq V]

/-- The walk sum restricted by a list of equations between positions. -/
def hom (A : Mat V) (cs : List (ZMod 6 × ZMod 6)) : ℚ :=
  ∑ x : ZMod 6 → V, if holds x cs then walk A x else 0

theorem motion_sum (A : Mat V) (hA : ∀ a b, A b a = A a b) (cs : List (ZMod 6 × ZMod 6))
    (g : ZMod 6 × Bool) :
    ∑ x : ZMod 6 → V, (if holds (x ∘ Necklace.turn g) cs then walk A x else 0) = hom A cs :=
  Fintype.sum_equiv (relabel g) _ _ fun x => by
    rw [walk_turn A hA]
    rfl

theorem pattern_sum (A : Mat V) (hA : ∀ a b, A b a = A a b) :
    ∑ x : ZMod 6 → V, walk A x * pattern x =
      12 * (shapes.map fun s => (s.1 : ℚ) * hom A s.2).sum := by
  have hx : ∀ x : ZMod 6 → V, walk A x * pattern x =
      (motions.map fun g => (shapes.map fun s =>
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
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  rfl

/-- The labeled six-cycles are the injective closed walks. -/
theorem labeled_sum (N : V → List V) :
    ((Necklace.labeled 6 N).card : ℚ) =
      ∑ x : ZMod 6 → V, if Function.Injective x then walk (Four.adjacency N) x else 0 := by
  have he : ((Necklace.labeled 6 N).card : ℚ) =
      ∑ x, if x ∈ Necklace.labeled 6 N then (1:ℚ) else 0 := by simp
  rw [he]
  apply sum_congr rfl
  intro x _
  simp only [Necklace.labeled_iff, walk, Four.adjacency, adj, of_apply, List.mem_toFinset,
    prod_boole, mem_univ, true_implies]
  by_cases hi : Function.Injective x <;> simp [hi]

omit [Fintype V] in
theorem twelve (N : V → List V) (hn : ∀ a, a ∉ N a) (x : ZMod 6 → V) :
    12 * (if Function.Injective x then walk (Four.adjacency N) x else 0) =
      walk (Four.adjacency N) x * pattern x := by
  by_cases hw : walk (Four.adjacency N) x = 0
  · simp [hw]
  have hx : ∀ i, x i ≠ x (i+1) := by
    intro i e
    have h := (prod_ne_zero_iff.mp hw) i (mem_univ _)
    simp only [Four.adjacency, adj, of_apply, List.mem_toFinset, e] at h
    exact h (ite_eq_right (hn _))
  rw [pattern_eq x hx]
  split_ifs <;> push_cast <;> ring

/-- Twelve times the labeled six-cycle count is the signed sum of kernel-restricted walk
sums over the 12 orbit representatives. -/
theorem labeled_eq (N : V → List V) (hn : ∀ a, a ∉ N a) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    ((Necklace.labeled 6 N).card : ℚ) =
      (shapes.map fun s => (s.1 : ℚ) * hom (Four.adjacency N) s.2).sum := by
  have hA : ∀ a b, Four.adjacency N b a = Four.adjacency N a b := by
    intro a b
    simp only [Four.adjacency, adj, of_apply, List.mem_toFinset, hs a b]
  have h := pattern_sum (Four.adjacency N) hA
  simp only [← twelve N hn, ← mul_sum, ← labeled_sum] at h
  linarith

end

end DyadicRank.Six

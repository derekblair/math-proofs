import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Balanced product and remainder trees. All products and remainders
are charged by one cost function on the operand bit lengths. It only
needs to be monotone and superadditive. A quasi-linear integer
multiplication and division routine is assumed, not implemented. -/
namespace DyadicRank.Batch

/-- The number of binary digits, zero for zero. -/
def bits (x : ℕ) := Nat.clog 2 (x+1)

theorem lt_two_pow (x : ℕ) : x < 2^bits x := Nat.le_pow_clog (by decide) _

theorem bits_mono {x y : ℕ} (h : x ≤ y) : bits x ≤ bits y :=
  Nat.clog_mono_right 2 (by omega)

theorem bits_le {x k : ℕ} (h : x < 2^k) : bits x ≤ k :=
  Nat.clog_le_of_le_pow h

theorem bits_mul (x y : ℕ) : bits (x*y) ≤ bits x + bits y := by
  apply bits_le
  have hx := lt_two_pow x
  have hy := lt_two_pow y
  rw [pow_add]
  calc
    x*y ≤ (2^bits x - 1)*(2^bits y - 1) := Nat.mul_le_mul (by omega) (by omega)
    _ < 2^bits x * 2^bits y := by
      have h₁ : 0 < 2^bits x := by positivity
      have h₂ : 0 < 2^bits y := by positivity
      calc
        _ ≤ (2^bits x - 1)*2^bits y := Nat.mul_le_mul_left _ (by omega)
        _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) h₂

/-- Charges for N-bit operands. `mono` and `super` hold for example for
`fun N => N * (Nat.clog 2 N + 1)`. -/
structure Rate (M : ℕ → ℕ) : Prop where
  mono : Monotone M
  super : ∀ a b, M a + M b ≤ M (a+b)

theorem quasi : Rate (fun N => N * (Nat.clog 2 N + 1)) where
  mono := fun a b h => Nat.mul_le_mul h (Nat.succ_le_succ (Nat.clog_mono_right 2 h))
  super a b := by
    have ha : Nat.clog 2 a ≤ Nat.clog 2 (a+b) := Nat.clog_mono_right 2 (by omega)
    have hb : Nat.clog 2 b ≤ Nat.clog 2 (a+b) := Nat.clog_mono_right 2 (by omega)
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

/-- A multiplication routine attaining the charge `M`: on operands below
`2^N` it returns their product and at most `M N` cells. -/
structure Multiplier (M : ℕ → ℕ) where
  run : ℕ → ℕ → ℕ → ℕ × ℕ
  spec : ∀ N x y, x < 2^N → y < 2^N → (run N x y).1 = x * y ∧ (run N x y).2 ≤ M N

/-- Multiply at the sum of the two bit lengths, the width that `Rate` charges. -/
def Multiplier.mul {M : ℕ → ℕ} (m : Multiplier M) (a b : ℕ) := m.run (bits a + bits b) a b

theorem Multiplier.mul_spec {M : ℕ → ℕ} (m : Multiplier M) (a b : ℕ) :
    (m.mul a b).1 = a * b ∧ (m.mul a b).2 ≤ M (bits a + bits b) :=
  m.spec _ a b ((lt_two_pow a).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    ((lt_two_pow b).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

inductive ModTree
  | none
  | leaf (q : ℕ)
  | node (l r : ModTree)

namespace ModTree

def prod : ModTree → ℕ
  | none => 1
  | leaf q => q
  | node l r => l.prod * r.prod

def toList : ModTree → List ℕ
  | none => []
  | leaf q => [q]
  | node l r => l.toList ++ r.toList

def height : ModTree → ℕ
  | node l r => max l.height r.height + 1
  | _ => 0

/-- Leaf bit lengths, with one for the empty product. -/
def weight : ModTree → ℕ
  | none => 1
  | leaf q => bits q
  | node l r => l.weight + r.weight

theorem bits_prod (t : ModTree) : bits t.prod ≤ t.weight := by
  induction t with
  | none => decide
  | leaf q => exact le_rfl
  | node l r hl hr => exact (bits_mul _ _).trans (Nat.add_le_add hl hr)

theorem prod_pos (t : ModTree) (h : ∀ q ∈ t.toList, 0 < q) : 0 < t.prod := by
  induction t with
  | none => exact Nat.one_pos
  | leaf q => exact h q (List.mem_singleton_self q)
  | node l r hl hr =>
    simp only [toList, List.mem_append] at h
    exact Nat.mul_pos (hl fun q hq => h q (Or.inl hq)) (hr fun q hq => h q (Or.inr hq))

/-- Pass a residue modulo the node product down to every leaf. -/
def down : ModTree → ℕ → List ℕ
  | none, _ => []
  | leaf _, x => [x]
  | node l r, x => l.down (x % l.prod) ++ r.down (x % r.prod)

theorem down_mod (t : ModTree) (y : ℕ) : t.down (y % t.prod) = t.toList.map (y % ·) := by
  induction t generalizing y with
  | none => rfl
  | leaf q => rfl
  | node l r hl hr =>
    simp only [down, prod, toList, List.map_append]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl), Nat.mod_mod_of_dvd _ (Dvd.intro_left _ rfl), hl, hr]

def residues (t : ModTree) (y : ℕ) := t.down (y % t.prod)

theorem residues_eq (t : ModTree) (y : ℕ) : t.residues y = t.toList.map (y % ·) :=
  down_mod t y

variable (M : ℕ → ℕ)

/-- One multiplication per internal node, forming its product. -/
def mulCost : ModTree → ℕ
  | node l r => l.mulCost + r.mulCost + M (bits l.prod + bits r.prod)
  | _ => 0

/-- Two remainders per internal node, starting from its own residue. -/
def modCost : ModTree → ℕ → ℕ
  | node l r, x => M (bits x + bits l.prod) + M (bits x + bits r.prod) +
      (l.modCost (x % l.prod) + r.modCost (x % r.prod))
  | _, _ => 0

/-- The product tree, the root reduction of y and the descent. -/
def cost (t : ModTree) (y : ℕ) := t.mulCost M + M (bits y + bits t.prod) + t.modCost M (y % t.prod)

variable {M}

private theorem split (hM : Rate M) (a b h₁ h₂ : ℕ) (c : ℕ) :
    h₁ * M (c*a) + h₂ * M (c*b) ≤ max h₁ h₂ * M (c*(a+b)) := by
  calc
    _ ≤ max h₁ h₂ * M (c*a) + max h₁ h₂ * M (c*b) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _))
        (Nat.mul_le_mul_right _ (le_max_right _ _))
    _ ≤ _ := by
      rw [← mul_add, mul_add c]
      exact Nat.mul_le_mul_left _ (hM.super _ _)

theorem mulCost_le (hM : Rate M) (t : ModTree) : t.mulCost M ≤ t.height * M t.weight := by
  induction t with
  | none => exact Nat.zero_le _
  | leaf q => exact Nat.zero_le _
  | node l r hl hr =>
    have hs := split hM l.weight r.weight l.height r.height 1
    simp only [one_mul] at hs
    have hm := hM.mono (Nat.add_le_add (bits_prod l) (bits_prod r))
    simp only [mulCost, height, weight]
    rw [Nat.succ_mul]
    linarith [Nat.add_le_add hl hr]

theorem modCost_le (hM : Rate M) (t : ModTree) (h : ∀ q ∈ t.toList, 0 < q) (x : ℕ)
    (hx : x < t.prod) : t.modCost M x ≤ 2 * t.height * M (2 * t.weight) := by
  induction t generalizing x with
  | none => exact Nat.zero_le _
  | leaf q => exact Nat.zero_le _
  | node l r hl hr =>
    simp only [toList, List.mem_append] at h
    have h₁ : ∀ q ∈ l.toList, 0 < q := fun q hq => h q (Or.inl hq)
    have h₂ : ∀ q ∈ r.toList, 0 < q := fun q hq => h q (Or.inr hq)
    have il := hl h₁ (x % l.prod) (Nat.mod_lt _ (prod_pos l h₁))
    have ir := hr h₂ (x % r.prod) (Nat.mod_lt _ (prod_pos r h₂))
    have hb : bits x ≤ l.weight + r.weight :=
      (bits_mono hx.le).trans ((bits_mul _ _).trans (Nat.add_le_add (bits_prod l) (bits_prod r)))
    have ma : M (bits x + bits l.prod) ≤ M (2 * (l.weight + r.weight)) :=
      hM.mono (by have := bits_prod l; omega)
    have mb : M (bits x + bits r.prod) ≤ M (2 * (l.weight + r.weight)) :=
      hM.mono (by have := bits_prod r; omega)
    have hs := split hM l.weight r.weight l.height r.height 2
    simp only [modCost, height, weight]
    have e : 2 * (max l.height r.height + 1) * M (2 * (l.weight + r.weight)) =
        2 * (max l.height r.height * M (2 * (l.weight + r.weight))) +
          2 * M (2 * (l.weight + r.weight)) := by ring
    rw [e]
    have := Nat.add_le_add il ir
    rw [mul_assoc, mul_assoc, ← mul_add] at this
    linarith

theorem cost_le (hM : Rate M) (t : ModTree) (h : ∀ q ∈ t.toList, 0 < q) (y : ℕ) :
    t.cost M y ≤ M (bits y + t.weight) + 3 * t.height * M (2 * t.weight) := by
  have h₁ := mulCost_le hM t
  have h₂ := modCost_le hM t h (y % t.prod) (Nat.mod_lt _ (prod_pos t h))
  have h₃ : M (bits y + bits t.prod) ≤ M (bits y + t.weight) :=
    hM.mono (Nat.add_le_add_left (bits_prod t) _)
  have h₄ : t.height * M t.weight ≤ t.height * M (2 * t.weight) :=
    Nat.mul_le_mul_left _ (hM.mono (by omega))
  unfold cost
  nlinarith

theorem prod_eq (t : ModTree) : t.prod = t.toList.prod := by
  induction t with
  | none => rfl
  | leaf q => exact (List.prod_singleton).symm
  | node l r hl hr => rw [prod, toList, List.prod_append, hl, hr]

/-- The node products formed by an implemented multiplication, with its cells. -/
def prodRun (m : Multiplier M) : ModTree → ℕ × ℕ
  | none => (1, 0)
  | leaf q => (q, 0)
  | node l r =>
    let a := l.prodRun m
    let b := r.prodRun m
    let p := m.mul a.1 b.1
    (p.1, a.2 + b.2 + p.2)

theorem prodRun_spec (m : Multiplier M) (t : ModTree) :
    (t.prodRun m).1 = t.prod ∧ (t.prodRun m).2 ≤ t.mulCost M := by
  induction t with
  | none => exact ⟨rfl, Nat.zero_le _⟩
  | leaf q => exact ⟨rfl, Nat.zero_le _⟩
  | node l r hl hr =>
    obtain ⟨h₁, h₂⟩ := m.mul_spec l.prod r.prod
    simp only [prodRun, mulCost, prod]
    rw [hl.1, hr.1]
    exact ⟨h₁, by have := hl.2; have := hr.2; omega⟩

end ModTree

/-- Split a list at half its length. -/
def balanced : List ℕ → ModTree
  | [] => .none
  | [q] => .leaf q
  | a :: b :: t =>
    .node (balanced ((a :: b :: t).take ((t.length+2)/2)))
      (balanced ((a :: b :: t).drop ((t.length+2)/2)))
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_take, List.length_drop]
  all_goals omega

theorem balanced_toList (l : List ℕ) : (balanced l).toList = l := by
  induction l using balanced.induct with
  | case1 => rw [balanced]; rfl
  | case2 q => rw [balanced]; rfl
  | case3 a b t ih₁ ih₂ =>
    rw [balanced, ModTree.toList, ih₁, ih₂, List.take_append_drop]

theorem balanced_height (l : List ℕ) : (balanced l).height ≤ Nat.clog 2 l.length := by
  induction l using balanced.induct with
  | case1 => rw [balanced]; exact Nat.zero_le _
  | case2 q => rw [balanced]; exact Nat.zero_le _
  | case3 a b t ih₁ ih₂ =>
    rw [balanced, ModTree.height]
    simp only [List.length_cons, List.length_take, List.length_drop] at ih₁ ih₂ ⊢
    rw [Nat.clog_of_two_le (by decide) (by omega : 2 ≤ t.length + 1 + 1)]
    have e₁ : Nat.clog 2 (min ((t.length+2)/2) (t.length+1+1)) ≤
        Nat.clog 2 ((t.length+1+1+2-1)/2) := Nat.clog_mono_right 2 (by omega)
    have e₂ : Nat.clog 2 (t.length+1+1 - (t.length+2)/2) ≤
        Nat.clog 2 ((t.length+1+1+2-1)/2) := Nat.clog_mono_right 2 (by omega)
    exact Nat.succ_le_succ (max_le (ih₁.trans e₁) (ih₂.trans e₂))

theorem balanced_weight (l : List ℕ) (hl : l ≠ []) : (balanced l).weight = (l.map bits).sum := by
  induction l using balanced.induct with
  | case1 => exact absurd rfl hl
  | case2 q => rw [balanced]; simp [ModTree.weight]
  | case3 a b t ih₁ ih₂ =>
    have h₁ : List.take ((t.length+2)/2) (a :: b :: t) ≠ [] := by
      intro e
      have := congrArg List.length e
      simp only [List.length_take, List.length_cons, List.length_nil] at this
      omega
    have h₂ : List.drop ((t.length+2)/2) (a :: b :: t) ≠ [] := by
      intro e
      have := congrArg List.length e
      simp only [List.length_drop, List.length_cons, List.length_nil] at this
      omega
    rw [balanced, ModTree.weight, ih₁ h₁, ih₂ h₂, ← List.sum_append, ← List.map_append,
      List.take_append_drop]

theorem balanced_weight_le (l : List ℕ) : (balanced l).weight ≤ (l.map bits).sum + 1 := by
  rcases eq_or_ne l [] with rfl | hl
  · rw [balanced]; exact le_rfl
  · rw [balanced_weight l hl]; exact Nat.le_succ _

/-- Residues of y modulo every list entry, by the balanced trees. -/
def remainders (M : ℕ → ℕ) (l : List ℕ) (y : ℕ) :=
  let t := balanced l
  (t.residues y, t.cost M y)

theorem remainders_spec {M : ℕ → ℕ} (hM : Rate M) (l : List ℕ) (h : ∀ q ∈ l, 0 < q) (y : ℕ) :
    (remainders M l y).1 = l.map (y % ·) ∧
    (remainders M l y).2 ≤
      M (bits y + ((l.map bits).sum + 1)) +
        3 * Nat.clog 2 l.length * M (2 * ((l.map bits).sum + 1)) := by
  have ht := balanced_toList l
  refine ⟨by rw [remainders, ModTree.residues_eq, ht], ?_⟩
  have hc := ModTree.cost_le hM (balanced l) (by rw [ht]; exact h) y
  have hw := balanced_weight_le l
  have hh := balanced_height l
  refine hc.trans (Nat.add_le_add (hM.mono (by omega)) ?_)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) (hM.mono (by omega))

/-- The product tree of `remainders`, formed by an implemented multiplication
within the charge of `ModTree.mulCost_le`. -/
theorem products_run {M : ℕ → ℕ} (hM : Rate M) (m : Multiplier M) (l : List ℕ) :
    ((balanced l).prodRun m).1 = l.prod ∧
    ((balanced l).prodRun m).2 ≤ Nat.clog 2 l.length * M ((l.map bits).sum + 1) := by
  obtain ⟨h₁, h₂⟩ := ModTree.prodRun_spec m (balanced l)
  refine ⟨by rw [h₁, ModTree.prod_eq, balanced_toList], h₂.trans ?_⟩
  exact (ModTree.mulCost_le hM _).trans
    (Nat.mul_le_mul (balanced_height l) (hM.mono (balanced_weight_le l)))

end DyadicRank.Batch

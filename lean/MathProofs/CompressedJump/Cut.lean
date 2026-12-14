import MathProofs.CompressedJump.Power

/-!
# Full-type cut certificates for maxima

A deleted letter has credit two, an isolated survivor zero, a grouped
survivor one. Charge one unit for each group present. Soundness needs no
graph min-max theorem, connectedness test or optimality premise.
-/

namespace CompressedJump
variable {α : Type*}

structure Cut (α : Type*) where
  deleted : α → Bool
  group : α → Option Nat

namespace Cut

def tag (c : Cut α) (a : α) := if c.deleted a then none else c.group a

def credit (c : Cut α) (a : α) : Nat :=
  if c.deleted a then 2 else if (c.group a).isSome then 1 else 0

def reserve (c : Cut α) : List α → Nat
  | [] => 0
  | x :: _ => if c.deleted x then 1 else 0

def groups (c : Cut α) (w : List α) := (w.filterMap c.tag).dedup.length

def budget (c : Cut α) : List α → Nat
  | [] => 0
  | x :: xs => c.credit x + c.budget xs

def packed (c : Cut α) : Code α → Nat
  | [] => 0
  | (w,n) :: d => n * c.budget w + c.packed d

theorem budget_append (c : Cut α) (u v : List α) :
    c.budget (u ++ v) = c.budget u + c.budget v := by
  induction u with
  | nil => simp [budget]
  | cons x xs ih => simp [budget, ih, Nat.add_assoc]

theorem budget_copies (c : Cut α) (w : List α) (n : Nat) :
    c.budget (copies w n) = n * c.budget w := by
  induction n with
  | zero => simp [copies, budget]
  | succ n ih => rw [copies, budget_append, ih, Nat.succ_mul]

theorem packed_eq (c : Cut α) (d : Code α) : c.packed d = c.budget (decode d) := by
  induction d with
  | nil => rfl
  | cons f d ih =>
    obtain ⟨w,n⟩ := f
    rw [packed, decode_cons, budget_append, budget_copies, ih]

theorem budget_perm (c : Cut α) {u v : List α} (e : u.Perm v) :
    c.budget u = c.budget v := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [budget, ih]
  | swap => simp only [budget]; omega
  | trans _ _ i j => exact i.trans j

theorem groups_congr (c : Cut α) {u v : List α} (e : ∀ x, x ∈ u ↔ x ∈ v) :
    c.groups u = c.groups v := by
  unfold groups
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _)).mpr
  intro b
  simp only [List.mem_dedup, List.mem_filterMap, e]

variable [PartialOrder α]

/-- Incomparable survivors have to share a group. Two distinct
components may be given the same group at the price of a weaker bound. -/
def Valid (c : Cut α) : Prop :=
  ∀ x y, c.deleted x = false → c.deleted y = false → ¬ x ≤ y → ¬ y ≤ x →
    ∃ k, c.group x = some k ∧ c.group y = some k

variable [DecidableLE α]

omit [PartialOrder α] [DecidableLE α] in
theorem rise (c : Cut α) (x : α) (w : List α) :
    c.reserve (x :: w) + c.groups (x :: w) ≤ c.credit x + c.groups w := by
  cases hx : c.deleted x with
  | true => simp [reserve, credit, groups, tag, hx]
  | false =>
    cases hg : c.group x with
    | none => simp [reserve, credit, groups, tag, hx, hg]
    | some k =>
      simp only [reserve, credit, groups, List.filterMap_cons, tag, hx, hg]
      simp [List.dedup_cons]
      split <;> simp; omega

theorem step {c : Cut α} (hc : c.Valid) (x y : α) (w : List α) (ok : ¬ y < x) :
    edge (some x) y + c.reserve (x :: y :: w) + c.groups (x :: y :: w) ≤
      c.credit x + c.reserve (y :: w) + c.groups (y :: w) := by
  have hr := c.rise x (y :: w)
  have he := edge_le (some x) y
  by_cases xy : x ≤ y
  · rw [show edge (some x) y = 0 by simp [edge, xy]]
    omega
  have yx : ¬ y ≤ x := fun h => ok (lt_of_le_not_ge h xy)
  cases hy : c.deleted y with
  | true =>
    have h : c.reserve (y :: w) = 1 := by simp [reserve, hy]
    omega
  | false =>
    cases hx : c.deleted x with
    | true =>
      have eq : c.groups (x :: y :: w) = c.groups (y :: w) := by
        simp [groups, List.filterMap_cons, tag, hx]
      rw [eq]
      simp only [reserve, credit, hx, hy, ↓reduceIte, Bool.false_eq_true] at *
      omega
    | false =>
      obtain ⟨k, h1, h2⟩ := hc x y hx hy xy yx
      have eq : c.groups (x :: y :: w) = c.groups (y :: w) := by
        simp [groups, tag, hx, hy, h1, h2, List.dedup_cons_of_mem]
      rw [eq]
      simp [reserve, credit, hx, hy, h1]
      omega

theorem bound {c : Cut α} (hc : c.Valid) {w : List α} (hw : Legal w) :
    jumps w + c.reserve w + c.groups w ≤ c.budget w := by
  induction w with
  | nil => simp [jumps, reserve, groups, budget]
  | cons x w ih =>
    specialize ih (legal_cons.mp hw).2
    cases w with
    | nil =>
      have := c.rise x []
      simpa [reserve, jumps, budget, groups, edge] using this
    | cons y w =>
      have st := step hc x y w ((legal_cons.mp hw).1 y (by simp))
      rw [budget]
      simp only [jumps, score_cons, show ∀ a : α, edge none a = 0 from fun _ => rfl] at ih ⊢
      omega

/-- If this check passes, a high-scoring word is optimal among *all*
orders of these labels, including ones with no supplied compression. -/
theorem upper {c : Cut α} (hc : c.Valid) (d : Code α) {w : List α}
    (hw : Legal w) (e : w.Perm (decode d)) :
    jumps w + c.groups (skeleton d) ≤ c.packed d := by
  have h := bound hc hw
  rw [packed_eq, ← c.budget_perm e, c.groups_congr
    (u := skeleton d) (v := w) (fun _ => mem_skeleton.trans e.symm.mem_iff)]
  omega

theorem maximum [DecidableEq α] {c : Cut α} (hc : c.Valid) {L : α → Nat} (d : Code α)
    (hd : Fits L (decode d)) (tight : c.packed d ≤ scan none d + c.groups (skeleton d))
    {w : List α} (hw : Fits L w) : jumps w ≤ scan none d := by
  have h := upper hc d hw.1 (List.perm_iff_count.mpr fun x => (hw.2 x).trans (hd.2 x).symm)
  omega

end Cut
end CompressedJump

import MathProofs.PolyspacePoset.Components

/-! One deterministic maximal matching routine for all three levels.
The edge test can be any symmetric test, including the existence
of a cross comparison between two sets of labels. -/

namespace PolyspacePoset.Volume

variable {α : Type}

def members : Component α → List α
  | .single a => [a]
  | .pair a b => [a,b]

def remain : List (Component α) → List α
  | [] => []
  | .single x :: cs => x :: remain cs
  | .pair _ _ :: cs => remain cs

def pairs : List (Component α) → ℕ
  | [] => 0
  | .single _ :: cs => pairs cs
  | .pair _ _ :: cs => pairs cs+1

def first : Component α → α
  | .single x => x
  | .pair x _ => x

theorem first_mem (c : Component α) : first c ∈ members c := by cases c <;> simp [first,members]

theorem remains_mem {a : α} {cs : List (Component α)} (h : a ∈ remain cs) :
    a ∈ cs.flatMap members := by
  induction cs with
  | nil => simp [remain] at h
  | cons c cs ih =>
    cases c with
    | single x =>
      rcases List.mem_cons.mp h with rfl|g
      · simp [members]
      · exact List.mem_append_right _ (ih g)
    | pair x y => exact List.mem_append_right _ (ih h)

theorem lengths (cs : List (Component α)) :
    (cs.flatMap members).length = cs.length+pairs cs ∧
    (remain cs).length+pairs cs = cs.length := by
  induction cs with
  | nil => simp [pairs,remain]
  | cons c cs ih =>
    cases c <;> simp only [List.flatMap_cons,members,List.length_append,List.length_cons,
      List.length_nil,pairs,remain] <;> omega

variable [DecidableEq α]

def group (link : α → α → Bool) : ℕ → List α → List (Component α)
  | 0, xs => xs.map Component.single
  | _+1, [] => []
  | k+1, x::xs =>
    match xs.find? (link x) with
    | none => .single x :: group link k xs
    | some y => .pair x y :: group link k (xs.erase y)

def partition (link : α → α → Bool) (xs : List α) := group link xs.length xs

def grouped (link : α → α → Bool) : Component α → Prop
  | .single _ => True
  | .pair x y => link x y = true

structure Groups (link : α → α → Bool) (xs : List α) (cs : List (Component α)) : Prop where
  cover : (cs.flatMap members).Perm xs
  edges : ∀ c ∈ cs, grouped link c
  maximal : (remain cs).Pairwise (fun a b => link a b = false)

theorem group_spec (link : α → α → Bool) {xs : List α} {k : ℕ} (h : xs.length ≤ k) :
    Groups link xs (group link k xs) := by
  induction k generalizing xs with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    subst xs
    exact ⟨.nil,by simp [group],.nil⟩
  | succ k ih =>
    cases xs with
    | nil => exact ⟨.nil,by simp [group],.nil⟩
    | cons x xs =>
      rw [List.length_cons] at h
      rw [group]
      cases e : xs.find? (link x) with
      | none =>
        have r := ih (xs := xs) (by omega)
        refine ⟨.cons _ r.cover,?_,List.pairwise_cons.mpr ⟨?_,r.maximal⟩⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | g
          · trivial
          · exact r.edges c g
        · intro y hy
          have mem := r.cover.mem_iff.mp (remains_mem hy)
          have no := List.find?_eq_none.mp e y mem
          simpa using no
      | some y =>
        have mem := List.mem_of_find?_eq_some e
        have len := List.length_erase_le (a := y) (l := xs)
        have r := ih (xs := xs.erase y) (by omega)
        refine ⟨.cons _ ((List.Perm.cons y r.cover).trans
          (List.perm_cons_erase mem).symm),?_,r.maximal⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl|g
        · exact List.find?_some e
        · exact r.edges c g

theorem partition_spec (link : α → α → Bool) (xs : List α) :
    Groups link xs (partition link xs) := group_spec link le_rfl

end PolyspacePoset.Volume

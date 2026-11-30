import SignedRoster
import Mathlib.Logic.Equiv.Fin.Basic

namespace SumnerSignedRoster

abbrev Shape {I : Type*} (X : I → Type*) := Option (Σ i, X i)

/-- Internal arcs of the listed branches, plus a single signed attachment
between the root and each branch root. -/
def Joined {I : Type*} {X : I → Type*} (sgn : I → Bool) (r : ∀ i, X i)
    (a : ∀ i, X i → X i → Prop) : Shape X → Shape X → Prop
  | none, none => False
  | none, some ⟨i,x⟩ => sgn i = true ∧ x = r i
  | some ⟨i,x⟩, none => sgn i = false ∧ x = r i
  | some ⟨i,x⟩, some ⟨j,y⟩ => ∃ h : i = j, a j (h ▸ x) y

def graft : (n : Nat) → (Fin n → Bool × Forest) → Forest
  | 0, _ => .nil
  | n+1, b => .cons (b 0).1 (b 0).2 (graft n (fun i => b i.succ))

/-- Isolate the first branch from the root and all later branches. -/
def headSplit {n : Nat} (X : Fin (n+1) → Type*) :
    Shape X ≃ X 0 ⊕ Shape (fun i : Fin n => X i.succ) where
  toFun u := match u with
    | none => .inr none
    | some ⟨i,x⟩ => Fin.cases (motive := fun i => X i → _) Sum.inl
        (fun j y => .inr (some ⟨j,y⟩)) i x
  invFun u := match u with
    | .inl x => some ⟨0,x⟩
    | .inr none => none
    | .inr (some ⟨i,x⟩) => some ⟨i.succ,x⟩
  left_inv u := by
    rcases u with _ | ⟨i,x⟩
    · rfl
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩ <;> simp
  right_inv u := by rcases u with _ | (_ | ⟨i,x⟩) <;> simp

def shapeEquiv : (n : Nat) → (b : Fin n → Bool × Forest) →
    Shape (fun i => Vertex (b i).2) ≃ Vertex (graft n b)
  | 0, _ =>
    { toFun := fun _ => ()
      invFun := fun _ => none
      left_inv := by
        rintro (_ | ⟨i,_⟩)
        · rfl
        · exact i.elim0
      right_inv := by rintro ⟨⟩; rfl }
  | n+1, b =>
    (headSplit (fun i => Vertex (b i).2)).trans
      (Equiv.sumCongr (Equiv.refl _) (shapeEquiv n (fun i => b i.succ)))

@[simp] theorem shapeEquiv_root (n : Nat) (b : Fin n → Bool × Forest) :
    shapeEquiv n b none = root (graft n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Sum.inr (shapeEquiv n (fun i => b i.succ) none) =
      Sum.inr (root (graft n (fun i => b i.succ)))
    rw [ih]

@[simp] theorem shapeEquiv_zero {n : Nat} (b : Fin (n+1) → Bool × Forest)
    (x : Vertex (b 0).2) :
    shapeEquiv (n+1) b (some ⟨0,x⟩) = Sum.inl x := by
  simp [shapeEquiv, headSplit, Equiv.sumCongr, Sum.map]
  rfl

@[simp] theorem shapeEquiv_succ {n : Nat} (b : Fin (n+1) → Bool × Forest) (i : Fin n)
    (x : Vertex (b i.succ).2) :
    shapeEquiv (n+1) b (some ⟨i.succ,x⟩) = Sum.inr (shapeEquiv n (fun j => b j.succ) (some ⟨i,x⟩)) := by
  simp [shapeEquiv, headSplit, Equiv.sumCongr, Sum.map]
  rfl

private theorem joined_self_branch {I : Type*} {X : I → Type*} (sgn : I → Bool)
    (r : ∀ i, X i) (a : ∀ i, X i → X i → Prop) (i : I) (x y : X i) :
    Joined sgn r a (some ⟨i,x⟩) (some ⟨i,y⟩) ↔ a i x y := by
  change (∃ h : i = i, a i (h ▸ x) y) ↔ a i x y
  simp

private theorem joined_succ_branch {n : Nat} {X : Fin (n+1) → Type*}
    (sgn : Fin (n+1) → Bool) (r : ∀ i, X i) (a : ∀ i, X i → X i → Prop)
    (i j : Fin n) (x : X i.succ) (y : X j.succ) :
    Joined sgn r a (some ⟨i.succ,x⟩) (some ⟨j.succ,y⟩) ↔
    Joined (fun k : Fin n => sgn k.succ) (fun k => r k.succ) (fun k => a k.succ)
      (some ⟨i,x⟩) (some ⟨j,y⟩) := by
  by_cases h : i = j
  · subst j
    rw [joined_self_branch, joined_self_branch]
  · have q : i.succ ≠ j.succ := (Fin.succ_injective n).ne h
    simp [Joined, q, h]

theorem shapeEquiv_arc (n : Nat) (b : Fin n → Bool × Forest)
    (x y : Shape (fun i => Vertex (b i).2)) :
    Arc (graft n b) (shapeEquiv n b x) (shapeEquiv n b y) ↔
    Joined (fun i => (b i).1) (fun i => root (b i).2) (fun i => Arc (b i).2) x y := by
  induction n with
  | zero =>
    rcases x with _ | ⟨i,x⟩
    · rcases y with _ | ⟨i,y⟩
      · rfl
      · exact i.elim0
    · exact i.elim0
  | succ n ih =>
    let t : Fin n → Bool × Forest := fun i => b i.succ
    rcases x with _ | ⟨i,x⟩
    · rcases y with _ | ⟨j,y⟩
      · simpa only [shapeEquiv_root] using ih t none none
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
        ·
          simp only [shapeEquiv_root, shapeEquiv_zero]
          change ((b 0).1 = true ∧ root (graft n t) = root (graft n t) ∧ y = root (b 0).2) ↔ _
          simp [Joined]
        · simp only [shapeEquiv_root, shapeEquiv_succ]
          simpa only [shapeEquiv_root] using ih t none (some ⟨j,y⟩)
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
      · rcases y with _ | ⟨j,y⟩
        · simp only [shapeEquiv_zero, shapeEquiv_root]
          change ((b 0).1 = false ∧ x = root (b 0).2 ∧ root (graft n t) = root (graft n t)) ↔ _
          simp [Joined]
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
          ·
            simpa only [shapeEquiv_zero] using (joined_self_branch (fun k => (b k).1) (fun k => root (b k).2) (fun k => Arc (b k).2) 0 x y).symm
          · simp only [shapeEquiv_zero, shapeEquiv_succ]
            change ((b 0).1 = false ∧ x = root (b 0).2 ∧
              shapeEquiv n t (some ⟨j,y⟩) = root (graft n t)) ↔ _
            have no : shapeEquiv n t (some ⟨j,y⟩) ≠ root (graft n t) := by
              rw [← shapeEquiv_root n t]
              exact (shapeEquiv n t).injective.ne (by simp)
            simp [Joined, Ne.symm (Fin.succ_ne_zero j), no]
      · rcases y with _ | ⟨j,y⟩
        · simp only [shapeEquiv_succ, shapeEquiv_root]
          simpa only [shapeEquiv_root] using ih t (some ⟨i,x⟩) none
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
          ·
            simp only [shapeEquiv_succ, shapeEquiv_zero]
            change ((b 0).1 = true ∧ shapeEquiv n t (some ⟨i,x⟩) = root (graft n t) ∧
              y = root (b 0).2) ↔ _
            have no : shapeEquiv n t (some ⟨i,x⟩) ≠ root (graft n t) := by
              rw [← shapeEquiv_root n t]
              exact (shapeEquiv n t).injective.ne (by simp)
            simp [Joined, Fin.succ_ne_zero i, no]
          · simp only [shapeEquiv_succ]
            exact (ih t (some ⟨i,x⟩) (some ⟨j,y⟩)).trans
              (joined_succ_branch (fun k => (b k).1) (fun k => root (b k).2) (fun k => Arc (b k).2) i j x y).symm

#print axioms shapeEquiv_arc
#print axioms shapeEquiv_root
end SumnerSignedRoster

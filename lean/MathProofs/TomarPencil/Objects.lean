import MathProofs.TomarPencil.ExactCover

/-! Enumerating singleton rows. Each of the three packets contributes one
cell and one slot. Test all within-row exclusions before branching. -/
namespace TomarPencil.Board
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L]

abbrev Object (P L : Type*) := (Fin 3 × L) ⊕ (Fin 3 × P × P)
abbrev Choice (P L : Type*) := L × P × P

variable (B : Board P L) (i : Fin 4)

def slots (p : Fin 3) : Finset (P × P) :=
  (B.pool p (facing i p) ×ˢ B.Z).filter fun u =>
    ¬ ∃ l ∈ B.grid p, u.1 ∈ B.posts l ∧ u.2 ∈ B.ends l

omit [DecidableEq L] in
theorem mem_slots {p : Fin 3} {u : P × P} :
    u ∈ B.slots i p ↔ B.Slot p (facing i p) u.1 u.2 := by
  rw [slots,mem_filter,mem_product,Slot,and_assoc]

def objects : Finset (Object P L) :=
  univ.biUnion fun p : Fin 3 =>
    ((B.grid p).image fun l => Sum.inl (p,l)) ∪ ((B.slots i p).image fun u => Sum.inr (p,u))

theorem cell {p : Fin 3} {l : L} : Sum.inl (p,l) ∈ B.objects i ↔ l ∈ B.grid p := by
  simp [objects]

theorem slot {p : Fin 3} {u : P × P} : Sum.inr (p,u) ∈ B.objects i ↔ u ∈ B.slots i p := by
  simp [objects]

def choices (p : Fin 3) := B.grid p ×ˢ B.slots i p

def together (v w : Choice P L) : Prop :=
  Disjoint (B.ends v.1) (B.ends w.1) ∧ v.2.2 ≠ w.2.2

def clear (v w : Choice P L) : Prop :=
  w.2.2 ∉ B.ends v.1 ∧ w.2.1 ∉ B.posts v.1

instance (v w : Choice P L) : Decidable (B.together v w) := by
  unfold together
  infer_instance

instance (v w : Choice P L) : Decidable (B.clear v w) := by
  unfold clear
  infer_instance

def pack (f : Fin 3 → Choice P L) : Finset (Object P L) :=
  univ.biUnion fun p => {Sum.inl (p,(f p).1),Sum.inr (p,(f p).2)}

def triple (x y z : Choice P L) (p : Fin 3) :=
  if p = 0 then x else if p = 1 then y else z

def poolRows : Finset (Finset (Object P L)) :=
  (B.choices i 0).biUnion fun x =>
    (B.choices i 1).biUnion fun y =>
      (B.choices i 2).biUnion fun z =>
        let f := triple x y z
        if (∀ p q, p ≠ q → B.together (f p) (f q)) ∧ (∀ p q, B.clear (f p) (f q))
        then {pack f} else ∅

theorem pack_mem (f : Fin 3 → Choice P L) (a : ∀ p, f p ∈ B.choices i p)
    (b : ∀ p q, p ≠ q → B.together (f p) (f q)) (c : ∀ p q, B.clear (f p) (f q)) :
    pack f ∈ B.poolRows i := by
  have e : triple (f 0) (f 1) (f 2) = f := by funext p; fin_cases p <;> rfl
  refine mem_biUnion.mpr ⟨_,a 0,mem_biUnion.mpr ⟨_,a 1,mem_biUnion.mpr ⟨_,a 2,?_⟩⟩⟩
  dsimp only
  rw [e,ite_eq_left ⟨b,c⟩]
  exact mem_singleton_self _

end TomarPencil.Board

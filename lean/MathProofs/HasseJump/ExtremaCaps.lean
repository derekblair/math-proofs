import MathProofs.HasseJump.ExtremaWeave

/-! # What survives at a colour boundary

An extreme is available exactly when one vertex attains it and that
vertex has the corresponding slot free. Ties between different colours
are preserved, including ties between the two ends of one colour.
-/
namespace HasseJump.Extrema
open Finset Sheets SignedBags URMTreewidth
open scoped Classical
noncomputable section

def toward (d : Bool) (x y : ℕ) : Prop := if d then x ≤ y else y ≤ x

theorem chain {d : Bool} {x y z : ℕ} (a : toward d x y) (b : toward d y z) :
    toward d x z := by
  cases d
  · exact le_trans b a
  · exact le_trans a b

theorem coincide {d : Bool} {x y : ℕ} (a : toward d x y) (b : toward d y x) : x = y := by
  cases d
  · exact le_antisymm b a
  · exact le_antisymm a b

variable {V K : Type}

def Best (U : Finset V) (d : Bool) (f : V → ℕ) (x : V) : Prop :=
  x ∈ U ∧ ∀ y ∈ U, toward d (f y) (f x)

def Ready (U : Finset V) (d : Bool) (f : V → ℕ) (P : V → Prop) : Prop :=
  ∀ x, Best U d f x → P x ∧ ∀ y, Best U d f y → y = x

variable {U A : Finset V} {d : Bool} {f g : V → ℕ} {x y : V}

theorem Best.eq (a : Best U d f x) (b : Best U d f y) : f x = f y :=
  coincide (b.2 _ a.1) (a.2 _ b.1)

theorem Best.of_eq (a : Best U d f x) (hy : y ∈ U) (e : f y = f x) : Best U d f y :=
  ⟨hy,fun z hz => by rw [e]; exact a.2 z hz⟩

theorem best_same (s : U ⊆ A) (h : Same A f g) : Best U d f x ↔ Best U d g x := by
  unfold Best
  apply and_congr_right
  intro hx
  refine forall_congr' fun y => forall_congr' fun hy => ?_
  cases d
  · exact h x (s hx) y (s hy)
  · exact h y (s hy) x (s hx)

theorem ready_same (s : U ⊆ A) (h : Same A f g) {P Q : V → Prop}
    (a : ∀ x ∈ U, P x ↔ Q x) : Ready U d f P ↔ Ready U d g Q := by
  unfold Ready
  simp only [best_same s h]
  exact forall_congr' fun x => forall_congr' fun hx => and_congr_left fun _ => a x hx.1

theorem attained (h : U.Nonempty) (d : Bool) (f : V → ℕ) : ∃ x, Best U d f x := by
  cases d
  · exact exists_min_image U f h
  · exact exists_max_image U f h

section
variable [Nonempty V]

def pick (U : Finset V) (d : Bool) (f : V → ℕ) :=
  if h : U.Nonempty then Classical.choose (attained h d f) else Classical.choice (inferInstance : Nonempty V)

theorem picked (h : U.Nonempty) (d : Bool) (f : V → ℕ) : Best U d f (pick U d f) := by
  rw [pick,dite_eq_left h]
  exact Classical.choose_spec (attained h d f)

end

variable {J : Finset K} {D : K → Finset V}

/-- Description of all attaining vertices after coalescing classes. -/
theorem best_group (cover : ∀ x, x ∈ U ↔ ∃ i ∈ J, x ∈ D i)
    (rep : K → V) (ok : ∀ i ∈ J, Best (D i) d f (rep i)) :
    Best U d f x ↔ ∃ i, Best J d (f ∘ rep) i ∧ Best (D i) d f x := by
  constructor
  · intro b
    obtain ⟨i,hi,hx⟩ := (cover _).mp b.1
    have bi : Best (D i) d f x :=
      ⟨hx,fun y hy => b.2 y ((cover _).mpr ⟨i,hi,hy⟩)⟩
    refine ⟨i,⟨hi,fun j hj => ?_⟩,bi⟩
    simp only [Function.comp_apply,← bi.eq (ok i hi)]
    exact b.2 _ ((cover _).mpr ⟨j,hj,(ok j hj).1⟩)
  · rintro ⟨i,hi,hx⟩
    refine ⟨(cover _).mpr ⟨i,hi.1,hx.1⟩,fun y hy => ?_⟩
    obtain ⟨j,hj,hy⟩ := (cover _).mp hy
    rw [hx.eq (ok i hi.1)]
    exact chain ((ok j hj).2 _ hy) (hi.2 j hj)

theorem ready_group (cover : ∀ x, x ∈ U ↔ ∃ i ∈ J, x ∈ D i)
    (dis : ∀ i ∈ J, ∀ j ∈ J, ∀ x ∈ D i, x ∈ D j → i = j)
    (rep : K → V) (ok : ∀ i ∈ J, Best (D i) d f (rep i)) (P : V → Prop) :
    Ready U d f P ↔ Ready J d (f ∘ rep) (fun i => Ready (D i) d f P) := by
  have e (x : V) := best_group (x := x) cover rep ok
  constructor
  · intro a i hi
    constructor
    · intro x hx
      have b := a x ((e x).mpr ⟨i,hi,hx⟩)
      exact ⟨b.1,fun y hy => b.2 _ ((e y).mpr ⟨i,hi,hy⟩)⟩
    · intro j hj
      have eq := (a _ ((e _).mpr ⟨i,hi,ok i hi.1⟩)).2 _ ((e _).mpr ⟨j,hj,ok j hj.1⟩)
      exact dis j hj.1 i hi.1 _ (ok j hj.1).1 (eq.symm ▸ (ok i hi.1).1)
  · intro a x hx
    obtain ⟨i,hi,ix⟩ := (e x).mp hx
    have b := (a _ hi).1 x ix
    refine ⟨b.1,fun y hy => ?_⟩
    obtain ⟨j,hj,jy⟩ := (e y).mp hy
    have h := (a _ hi).2 j hj
    subst j
    exact b.2 y jy

end
end HasseJump.Extrema

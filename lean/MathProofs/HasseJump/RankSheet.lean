import MathProofs.HasseJump.SignedBags

/-! # Restricting dense orders and summing over the restrictions -/
namespace HasseJump.Sheets
open Finset URMTreewidth SignedBags
open scoped Classical

variable {V : Type} [DecidableEq V] {A B D : Finset V} {f g h : V → ℕ}

def Same (A : Finset V) (f g : V → ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, f x ≤ f y ↔ g x ≤ g y

omit [DecidableEq V] in
theorem Same.symm (u : Same A f g) : Same A g f :=
  fun x hx y hy => (u x hx y hy).symm

omit [DecidableEq V] in
theorem Same.trans (u : Same A f g) (v : Same A g h) : Same A f h :=
  fun x hx y hy => (u x hx y hy).trans (v x hx y hy)

omit [DecidableEq V] in
theorem Same.sub (u : Same A f g) (s : B ⊆ A) : Same B f g :=
  fun x hx y hy => u x (s hx) y (s hy)

omit [DecidableEq V] in
theorem Same.eq (u : Same A f g) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    f x = f y ↔ g x = g y := by
  constructor
  · exact fun e => le_antisymm ((u x hx y hy).mp e.le) ((u y hy x hx).mp e.ge)
  · exact fun e => le_antisymm ((u x hx y hy).mpr e.le) ((u y hy x hx).mpr e.ge)

omit [DecidableEq V] in
theorem Same.lt (u : Same A f g) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    f x < f y ↔ g x < g y := by
  rw [← not_le,← not_le,u y hy x hx]

theorem Same.code (u : Same A f g) {l : List V} (sub : l.toFinset ⊆ A) :
    codeL l f = codeL l g := by
  refine List.map_congr_left fun x hx => congrArg List.length (List.filter_congr fun y hy => ?_)
  rw [decide_eq_decide]
  exact u y (sub (List.mem_toFinset.mpr hy)) x (sub (List.mem_toFinset.mpr hx))

theorem same_of_code {l : List V} (nd : l.Nodup) (e : codeL l f = codeL l g) :
    Same l.toFinset f g := by
  intro x hx y hy
  have a := List.mem_toFinset.mp hx
  have b := List.mem_toFinset.mp hy
  have t := (codeL_mono l f nd a b).1
  rw [e] at t
  exact t.symm.trans (codeL_mono l g nd a b).1

noncomputable def compress (A : Finset V) (f : V → ℕ) : WeakOrder A :=
  WeakOrder.ofRatFun fun x : A => (f x.val : ℚ)

theorem compressed (A : Finset V) (f : V → ℕ) : Same A f (rank (compress A f)) := by
  intro x hx y hy
  simp only [rank,dite_eq_left hx,dite_eq_left hy]
  change _ ↔ (compress A f).level ⟨x,hx⟩ ≤ (compress A f).level ⟨y,hy⟩
  rw [compress,WeakOrder.ofRatFun_le_iff]
  simp

theorem image_rank (a : WeakOrder A) :
    A.image (rank a) = range a.numLevels.val := by
  ext i
  rw [mem_range,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa only [rank,dite_eq_left hx] using (a.level ⟨x,hx⟩).isLt
  · intro hi
    obtain ⟨x,hx⟩ := a.surj ⟨i,hi⟩
    exact ⟨x.val,x.property,by simp only [rank,dite_eq_left x.property,hx]⟩

/-- The number of distinct lower levels reads the numerical rank. -/
theorem lower_card (a : WeakOrder A) {x : V} (hx : x ∈ A) :
    ((A.filter fun y => rank a y < rank a x).image (rank a)).card = rank a x := by
  have lt : rank a x < a.numLevels.val := by
    simpa only [rank,dite_eq_left hx] using (a.level ⟨x,hx⟩).isLt
  have e : (A.filter fun y => rank a y < rank a x).image (rank a) = range (rank a x) := by
    ext i
    rw [mem_range,mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (mem_filter.mp hy).2
    · intro h
      have m : i ∈ A.image (rank a) := by rw [image_rank]; exact mem_range.mpr (h.trans lt)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp m
      exact ⟨y,mem_filter.mpr ⟨hy,h⟩,rfl⟩
  rw [e,card_range]

theorem Same.card (u : Same A f g) :
    (A.image f).card = (A.image g).card := by
  have nd := nodup_toList A
  have c := u.code (l := A.toList) (by simp)
  have e : (codeL A.toList f).toFinset.card = (codeL A.toList g).toFinset.card :=
    congrArg (fun l : List ℕ => l.toFinset.card) c
  rw [classes _ _ nd,classes _ _ nd] at e
  simpa using e

theorem unique {a b : WeakOrder A} (u : Same A (rank a) (rank b)) : a = b := by
  have c := u.card
  rw [image_rank,image_rank,card_range,card_range] at c
  refine WeakOrder.ext (Fin.ext c) fun x => ?_
  have e : (A.filter fun y => rank a y < rank a x.val) =
      (A.filter fun y => rank b y < rank b x.val) :=
    filter_congr fun _ hy => u.lt hy x.property
  have d := (u.sub (filter_subset (fun y => rank a y < rank a x.val) A)).card
  rw [lower_card a x.property,e,lower_card b x.property] at d
  simpa only [rank,dite_eq_left x.property] using d

theorem compress_eq (a : WeakOrder A) :
    compress A f = a ↔ Same A f (rank a) := by
  constructor
  · rintro rfl
    exact compressed A f
  · intro u
    exact unique ((compressed A f).symm.trans u)

theorem levels (A : Finset V) (f : V → ℕ) :
    (compress A f).numLevels.val = (A.image f).card := by
  have e := (compressed A f).card
  rw [image_rank,card_range] at e
  exact e.symm

/-- Keep the ambient sheet explicit, so a fibre may use a different
overlapping sheet for each fixed restriction. -/
theorem splitSum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → β) (F : α → ℤ) :
    ∑ x, F x = ∑ b, ∑ x, if p x = b then F x else 0 := by
  conv_rhs => rw [sum_comm]
  simp

theorem gluing (a : WeakOrder A) (b : WeakOrder B) (w : WeakOrder ↥(A ∪ B)) :
    IsGluing a b w ↔ Same A (rank w) (rank a) ∧ Same B (rank w) (rank b) := by
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · intro x hx y hy
      simp only [rank,dite_eq_left hx,dite_eq_left hy,dite_eq_left (mem_union_left B hx),
        dite_eq_left (mem_union_left B hy)]
      exact ha ⟨x,hx⟩ ⟨y,hy⟩
    · intro x hx y hy
      simp only [rank,dite_eq_left hx,dite_eq_left hy,dite_eq_left (mem_union_right A hx),
        dite_eq_left (mem_union_right A hy)]
      exact hb ⟨x,hx⟩ ⟨y,hy⟩
  · rintro ⟨ha,hb⟩
    constructor
    · intro x y
      have e := ha _ x.property _ y.property
      simp only [rank,dite_eq_left x.property,dite_eq_left y.property,dite_eq_left (mem_union_left B x.property),
        dite_eq_left (mem_union_left B y.property)] at e
      exact e
    · intro x y
      have e := hb _ x.property _ y.property
      simp only [rank,dite_eq_left x.property,dite_eq_left y.property,dite_eq_left (mem_union_right A x.property),
        dite_eq_left (mem_union_right A y.property)] at e
      exact e

end HasseJump.Sheets

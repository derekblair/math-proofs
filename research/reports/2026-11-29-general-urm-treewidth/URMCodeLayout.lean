import URMForestRankArray

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Finset
variable {I E : Type} {b q : ℕ}

/-- A blank keeps its lexicographic position but has no counter. -/
def coordinate (a : Fin b → Bool) (f : Fin q ≃ E) : Token b q → Option (Pins a E)
  | .inl x => if h : a x = true then some (.inl ⟨x,h⟩) else none
  | .inr e => some (.inr (f e))

def address (a : Fin b → Bool) (f : Fin q ≃ E) : Pins a E → Token b q :=
  Sum.map Subtype.val f.symm

theorem coordinate_iff (a : Fin b → Bool) (f : Fin q ≃ E) (x : Token b q) (i : Pins a E) :
    coordinate a f x = some i ↔ x = address a f i := by
  cases x with
  | inl x =>
    cases i with
    | inl i =>
      obtain ⟨y,hy⟩ := i
      by_cases h : a x = true
      · simp [coordinate,h,address]
      · have ne : x ≠ y := fun e => h (e.symm ▸ hy)
        simp [coordinate,h,address,ne]
    | inr e => by_cases h : a x = true <;> simp [coordinate,h,address]
  | inr x =>
    cases i with
    | inl i => simp [coordinate,address]
    | inr e =>
      obtain ⟨y,rfl⟩ := f.surjective e
      simp [coordinate,address]

def layout (a : Fin b → Bool) (f : Fin q ≃ E) :=
  (positions b q).map (coordinate a f)

def active (xs : List (Option I)) := xs.filterMap id

theorem active_mem (xs : List (Option I)) (i : I) : i ∈ active xs ↔ some i ∈ xs := by
  simp [active,List.mem_filterMap]

theorem layout_mem (a : Fin b → Bool) (f : Fin q ≃ E) (i : Pins a E) :
    some i ∈ layout a f := by
  have h : address a f i ∈ positions b q :=
    List.mem_toFinset.mp (by rw [(positions_spec b q).2.1]; exact mem_univ _)
  exact List.mem_map.mpr ⟨_,h,(coordinate_iff a f _ i).mpr rfl⟩

theorem layout_nodup (a : Fin b → Bool) (f : Fin q ≃ E) :
    (active (layout a f)).Nodup := by
  have aux (xs : List (Token b q)) (nd : xs.Nodup) :
      (active (xs.map (coordinate a f))).Nodup := by
    induction xs with
    | nil => simp [active]
    | cons x xs ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      rw [List.map_cons]
      cases h : coordinate a f x with
      | none => exact ih tail
      | some i =>
        change (i :: active (xs.map (coordinate a f))).Nodup
        apply List.nodup_cons.mpr
        refine ⟨?_,ih tail⟩
        intro hit
        obtain ⟨y,hy,eq⟩ := List.mem_map.mp ((active_mem _ i).mp hit)
        have same := ((coordinate_iff a f x i).mp h).trans
          ((coordinate_iff a f y i).mp eq).symm
        exact fresh (same.symm ▸ hy)
  exact aux _ (positions_spec b q).1

variable [Fintype E] [DecidableEq E]

def pinList (a : Fin b → Bool) (f : Fin q ≃ E) := active (layout a f)

theorem pinList_spec (a : Fin b → Bool) (f : Fin q ≃ E) :
    (pinList a f).Nodup ∧ (pinList a f).toFinset = univ ∧
      (pinList a f).length = Fintype.card (Pins a E) := by
  have nd : (pinList a f).Nodup := layout_nodup a f
  have full : (pinList a f).toFinset = univ := by
    ext i
    exact iff_of_true (List.mem_toFinset.mpr ((active_mem _ i).mpr (layout_mem a f i)))
      (mem_univ _)
  exact ⟨nd,full,by rw [← List.toFinset_card_of_nodup nd,full,card_univ]⟩

/-- The extra pin precedes all old occurrences, as in insertCodes. -/
def insertion (m : ℕ) : Fin (m+1) ≃ Option (Fin m) where
  toFun := Fin.cases none some
  invFun := fun e => e.elim 0 Fin.succ
  left_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp
  right_inv := by intro e; cases e <;> simp

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.coordinate_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.active_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.layout_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.layout_nodup
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pinList_spec

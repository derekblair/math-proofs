import URMLevelRoute

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
abbrev Weft := Chain Bool Bool
def path (w : Weft) := w.map (mark id id)
def bits (w : Weft) := profile (path w)
def seen (w : Weft) := picture (path w)

variable {A B D E : Finset ℚ}

def stitch (A B D E : Finset ℚ) (x : ℚ) : Level Bool Bool :=
  let a := decide (x ∈ D)
  let b := decide (x ∈ E)
  if x ∈ A then (if x ∈ B then .tie a b else .left a) else .right b

def mix (A B D E : Finset ℚ) := (asc (A ∪ B)).map (stitch A B D E)

theorem mix_route (A B D E : Finset ℚ) :
    (mix A B D E).map direction = route A B := by
  rw [mix,List.map_map]
  apply List.map_congr_left
  intro x _
  by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp [stitch,a,b,direction,colour]

theorem mix_mem (A B D E : Finset ℚ) : mix A B D E ∈ weave (mask A D) (mask B E) := by
  have aux (xs : List ℚ) (sub : ∀ x ∈ xs, x ∈ A ∪ B) :
      restrictL (xs.map (stitch A B D E)) =
        (xs.filter fun x => decide (x ∈ A)).map (fun x => decide (x ∈ D)) ∧
      restrictR (xs.map (stitch A B D E)) =
        (xs.filter fun x => decide (x ∈ B)).map (fun x => decide (x ∈ E)) := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨l,r⟩ := ih (fun i hi => sub i (List.mem_cons_of_mem _ hi))
      by_cases a : x ∈ A
      · by_cases b : x ∈ B <;> simp [stitch,a,b,restrictL,restrictR,l,r]
      · have b := (mem_union.mp (sub x (by simp))).resolve_left a
        simp [stitch,a,b,restrictL,restrictR,l,r]
  apply (weave_spec ..).mpr
  have eq := aux (asc (A ∪ B)) (by simp [asc])
  rw [asc_filter (show A ⊆ A ∪ B from subset_union_left),
      asc_filter (show B ⊆ A ∪ B from subset_union_right)] at eq
  exact eq

/-- Each full step contributes one level, even if it shows no pin.
The surviving directions are computed on the union of the pin sets. -/
theorem mix_marks (d : D ⊆ A) (e : E ⊆ B) :
    bits (mix A B D E) = mask (A ∪ B) (D ∪ E) ∧ seen (mix A B D E) = route D E := by
  have step (x : ℚ) :
      mark id id (stitch A B D E x) =
        if x ∈ D ∪ E then some (colour D E x) else none := by
    by_cases a : x ∈ A
    · by_cases b : x ∈ B
      · by_cases i : x ∈ D <;> by_cases j : x ∈ E <;>
          simp [stitch,mark,both,colour,a,b,i,j]
      · have j : x ∉ E := fun h => b (e h)
        by_cases i : x ∈ D <;> simp [stitch,mark,single,colour,a,b,i,j]
    · have i : x ∉ D := fun h => a (d h)
      by_cases j : x ∈ E <;> simp [stitch,mark,single,colour,a,i,j]
  have sub : D ∪ E ⊆ A ∪ B := union_subset_union d e
  unfold bits seen path mix mask route
  rw [← asc_filter sub]
  generalize asc (A ∪ B) = xs
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    unfold profile at ih ⊢
    obtain ⟨first,second⟩ := ih
    by_cases h : x ∈ D ∪ E
    · simp only [List.map_cons,step,if_pos h,decide_eq_true h,List.filter_cons,
        if_true,picture,first,second] <;> exact ⟨rfl,trivial⟩
    · simp only [List.map_cons,step,if_neg h,decide_eq_false h,List.filter_cons,
        Bool.false_eq_true,if_false,picture,first,second] <;> exact ⟨rfl,trivial⟩

theorem recover {l r : Profile} {w : Weft} (hw : w ∈ weave l r)
    (left : mask A D = l) (right : mask B E = r)
    (shape : route A B = w.map direction) : mix A B D E = w := by
  obtain ⟨a,b⟩ := (weave_spec ..).mp (mix_mem A B D E)
  obtain ⟨c,f⟩ := (weave_spec ..).mp hw
  exact chain_ext (a.trans (left.trans c.symm)) (b.trans (right.trans f.symm))
    ((mix_route ..).trans shape)

theorem realize_route {w : Weft} (hw : w ∈ weave (mask A D) (mask B E)) :
    ∃ f g : ℚ ↪o ℚ, route (A.image f) (B.image g) = w.map direction := by
  obtain ⟨l,r⟩ := (weave_spec ..).mp hw
  obtain ⟨C,F,eq,hc,hf⟩ := build_route w
  obtain ⟨f,a⟩ := align_set A C (by simp [hc,l,mask,asc])
  obtain ⟨g,b⟩ := align_set B F (by simp [hf,r,mask,asc])
  exact ⟨f,g,by rw [a,b,eq]⟩

/-- The concrete path list may repeat equal values. Reindex it by
the distinct full steps, before filtering by the visible code. -/
theorem matching_weave (l r : Profile) (u : List Move) :
    matchingPaths u (paths l r) =
      ((weave l r).filter fun w => decide (seen w = u)).map bits := by
  have e : (weave l r).map path = paths l r := by
    simpa only [List.map_id] using! mark_weave (id : Bool → Bool) id l r
  rw [← e]
  generalize weave l r = ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold matchingPaths at ih ⊢
    by_cases h : seen w = u
    · have a : picture (path w) = u := h
      simp only [List.map_cons,List.filter_cons,a,h,decide_true,if_true,ih] <;> rfl
    · have a : picture (path w) ≠ u := h
      simp [a,h,ih]

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.mix_route
#print axioms URMForestLift.Reduction.Cut.Census.mix_mem
#print axioms URMForestLift.Reduction.Cut.Census.mix_marks
#print axioms URMForestLift.Reduction.Cut.Census.recover
#print axioms URMForestLift.Reduction.Cut.Census.realize_route
#print axioms URMForestLift.Reduction.Cut.Census.matching_weave

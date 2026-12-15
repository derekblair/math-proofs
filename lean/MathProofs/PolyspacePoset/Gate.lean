import MathProofs.PolyspacePoset.VolumeRate
import Mathlib.Data.Finset.Max

/-! The strict test for a residual pair. Work in an arbitrary ordered
coordinate type, so the argument applies on each open real simplex.
U consists of the core successors of the lower residual label and L
of the core predecessors of the upper one. They may intersect. -/

namespace PolyspacePoset.Volume

open Finset

variable {α β : Type*} [DecidableEq α] [LinearOrder β] [Zero β] [One β]

def upper (f : α → β) (U : Finset α) : β :=
  (insert 1 (U.image f)).min' (insert_nonempty ..)

def lower (f : α → β) (L : Finset α) : β :=
  (insert 0 (L.image f)).max' (insert_nonempty ..)

variable {f : α → β} {U L : Finset α} {p t : List α} {z : α}

omit [DecidableEq α] [One β] in
theorem lower_lt {b : β} (hb : 0 < b) : lower f L < b ↔ ∀ x ∈ L, f x < b := by
  simp [lower,hb]

omit [DecidableEq α] [Zero β] in
theorem lt_upper {b : β} (hb : b < 1) : b < upper f U ↔ ∀ x ∈ U, b < f x := by
  simp [upper,hb]

omit [Zero β] in
theorem first_upper (ord : (p ++ z :: t).Pairwise (fun x y => f x < f y))
    (hz : f z < 1) (hu : U ⊆ (p ++ z :: t).toFinset) (enter : z ∈ U)
    (first : Disjoint U p.toFinset) : upper f U = f z := by
  apply le_antisymm
  · exact min'_le _ _ (mem_insert_of_mem (mem_image_of_mem f enter))
  apply le_min'
  intro v hv
  rcases mem_insert.mp hv with rfl|h
  · exact hz.le
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  have mem := List.mem_toFinset.mp (hu hx)
  have xs := (List.mem_append.mp mem).resolve_left
    (fun e => disjoint_left.mp first hx (List.mem_toFinset.mpr e))
  rcases List.mem_cons.mp xs with rfl|e
  · exact le_rfl
  · exact ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ e).le

/-- At the first upper hit, compare against the prefix before inserting
z. This includes the case where the two extrema have the same witness. -/
theorem strict_gate (ord : (p ++ z :: t).Pairwise (fun x y => f x < f y))
    (hz : 0 < f z ∧ f z < 1)
    (hu : U ⊆ (p ++ z :: t).toFinset) (hl : L ⊆ (p ++ z :: t).toFinset)
    (enter : z ∈ U) (first : Disjoint U p.toFinset) :
    lower f L < upper f U ↔ L ⊆ p.toFinset := by
  rw [first_upper ord hz.2 hu enter first, lower_lt hz.1]
  obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp ord
  constructor
  · intro h x hx
    have lt := h x hx
    rcases List.mem_append.mp (List.mem_toFinset.mp (hl hx)) with e|e
    · exact List.mem_toFinset.mpr e
    rcases List.mem_cons.mp e with rfl|e
    · exact (lt_irrefl _ lt).elim
    · exact (lt.asymm ((List.pairwise_cons.mp tail).1 _ e)).elim
  · exact fun h x hx => cross _ (List.mem_toFinset.mp (h hx)) z List.mem_cons_self

omit [DecidableEq α] in
theorem missing_bound (h01 : (0 : β) < 1) (hl : ∀ x ∈ L, f x < 1)
    (hu : ∀ x ∈ U, 0 < f x) (h : U = ∅ ∨ L = ∅) : lower f L < upper f U := by
  rcases h with rfl|rfl
  · simpa [upper] using (lower_lt h01).mpr hl
  · simpa [lower] using (lt_upper h01).mpr hu

/-- Substitute the actual previous-prefix predicate into the signed
area formula, including the zero-area correction at equality. -/
theorem signed_transition {q : α → ℚ}
    (ord : (p ++ z :: t).Pairwise (fun x y => q x < q y)) (hz : 0 < q z ∧ q z < 1)
    (hu : U ⊆ (p ++ z :: t).toFinset) (hl : L ⊆ (p ++ z :: t).toFinset)
    (enter : z ∈ U) (first : Disjoint U p.toFinset) (a d : ℚ) :
    let b := upper q U
    let c := lower q L
    let g : ℚ := if L ⊆ p.toFinset then 1 else 0
    (b-a)*(d-c) - (if c < b then (b-c)^2/2 else 0) =
      b*d-a*d+a*c-(1-g)*b*c-g*b^2/2-g*c^2/2 := by
  dsimp only
  simp only [strict_gate ord hz hu hl enter first]
  split <;> ring

end PolyspacePoset.Volume

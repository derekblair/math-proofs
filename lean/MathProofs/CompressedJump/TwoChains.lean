import MathProofs.CompressedJump.Certified

/-! # Exact two-chain endpoints for arbitrary, unexpanded lengths -/
namespace CompressedJump

variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLE α]

/-- The long chain has m+1+k labels and the short chain m+1. -/
def alternating (x y : α) (m k : Nat) : Code α := [([x,y],m+1), ([x],k)]

def loads (x y : α) (m k : Nat) (a : α) : Nat :=
  if a = x then m+1+k else if a = y then m+1 else 0

omit [DecidableLE α] in
theorem alternating_fits {x y : α} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) (m k : Nat) :
    Fits (loads x y m k) (decode (alternating x y m k)) := by
  have ne : x ≠ y := fun he => xy he.le
  constructor
  · have sub : ∀ a ∈ decode (alternating x y m k), a = x ∨ a = y := by
      intro a ha
      cases k <;> simp [alternating, copies_mem, show ∀ w : List α, copies w 0 = [] from
        fun _ => rfl] at ha
      · exact ha
      · exact ha.elim id Or.inl
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    rcases sub a ha with rfl | rfl <;> rcases sub b hb with rfl | rfl <;>
      first | exact lt_irrefl _ | exact fun h => xy h.le | exact fun h => yx h.le
  · intro a
    simp only [alternating, decode_cons, decode_nil, List.count_append, copies_count, loads]
    by_cases ax : a = x
    · subst a; simp [ne.symm]
    by_cases ay : a = y
    · subst a; simp [ne, ne.symm]
    simp [ax, ay, Ne.symm ax, Ne.symm ay]

omit [DecidableEq α] in
theorem alternating_score {x y : α} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) (m k : Nat) :
    scan none (alternating x y m k) = 2*(m+1) - (if k = 0 then 1 else 0) := by
  cases k <;> simp [alternating, scan, score, last, edge, xy, yx] <;> omega

/-- One group certifies the balanced case. Otherwise delete the short chain
and charge each remaining copy separately. -/
theorem alternating_maximum {x y : α} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) (m k : Nat)
    {w : List α} (hw : Fits (loads x y m k) w) :
    jumps w ≤ scan none (alternating x y m k) := by
  have ne : x ≠ y := fun he => xy he.le
  cases k with
  | zero =>
    let c : Cut α := ⟨fun _ => false, fun _ => some 0⟩
    have hc : c.Valid := fun _ _ _ _ _ _ => ⟨0, rfl, rfl⟩
    apply Cut.maximum hc _ (alternating_fits xy yx m 0) _ hw
    have pos : 1 ≤ c.groups (skeleton (alternating x y m 0)) := by
      have hm : x ∈ skeleton (alternating x y m 0) := mem_skeleton.mpr (by
        simp [alternating])
      have hg : 0 ∈ ((skeleton (alternating x y m 0)).filterMap c.tag).dedup :=
        List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨x,hm,rfl⟩)
      exact List.length_pos_of_mem hg
    rw [alternating_score xy yx]
    simp [alternating, Cut.packed, Cut.budget, Cut.credit, c] at pos ⊢
    omega
  | succ k =>
    let c : Cut α := ⟨fun a => decide (a ≠ x), fun _ => none⟩
    have hc : c.Valid := by
      intro a b ha hb ab _
      simp [c] at ha hb
      exact (ab (ha.trans hb.symm).le).elim
    apply Cut.maximum hc _ (alternating_fits xy yx m (k+1)) _ hw
    rw [alternating_score xy yx]
    simp [alternating, Cut.packed, Cut.budget, Cut.credit, c, ne.symm]
    omega

end CompressedJump

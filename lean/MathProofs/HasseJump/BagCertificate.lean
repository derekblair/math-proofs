import MathProofs.HasseJump.BagCheck

/-! # What a postorder certificate establishes

The width field must be the measured width of this tree. It is an
upper bound on graph treewidth. The tape alone certifies no lower bound.
-/

namespace HasseJump.Frontier.BagTree

variable {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G]

def checkAt (k : ℕ) (w : Tape) : Bool :=
  match readFin n w with
  | none => false
  | some T => validBit T G k

theorem checkAt_iff (k : ℕ) (w : Tape) :
    checkAt G k w = true ↔
      ∃ T : BagTree (Fin n), w = write Fin.val T ∧ Valid G T k := by
  constructor
  · unfold checkAt
    cases e : readFin n w with
    | none => intro h; cases h
    | some T =>
      exact fun h => ⟨T,(readFin_iff w T).mp e,(validBit_iff T G k).mp h⟩
  · rintro ⟨T,eq,h⟩
    rw [checkAt,(readFin_iff w T).mpr eq]
    exact (validBit_iff T G k).mpr h

def checkTape (k : ℕ) (w : Tape) : Bool :=
  decide (width w = k) && checkAt G k w

theorem checkTape_iff (k : ℕ) (w : Tape) :
    checkTape G k w = true ↔ width w = k ∧
      ∃ T : BagTree (Fin n), w = write Fin.val T ∧ Valid G T k := by
  rw [checkTape,Bool.and_eq_true,decide_eq_true_eq,checkAt_iff]

/-- With a fixed tape, the passing bounds form an upper interval and
the measured width is its least element, even for a single empty leaf. -/
theorem checkAt_width (k : ℕ) (w : Tape) :
    checkAt G k w = true ↔ checkTape G (width w) w = true ∧ width w ≤ k := by
  rw [checkAt_iff,checkTape_iff]
  constructor
  · rintro ⟨T,rfl,h⟩
    refine ⟨⟨rfl,T,rfl,h.full,?_⟩,(width_le Fin.val T k).mpr h.small⟩
    exact (width_le Fin.val T _).mp le_rfl
  · rintro ⟨⟨_,T,rfl,h⟩,le⟩
    exact ⟨T,rfl,h.full,(width_le Fin.val T k).mp le⟩

theorem checkTape_treewidth {k : ℕ} {w : Tape} (h : checkTape G k w = true) :
    treewidth G ≤ k := by
  obtain ⟨_,T,_,valid⟩ := (checkTape_iff G k w).mp h
  exact Nat.sInf_le (s := {t | TreewidthLE G t}) valid.treewidth

end HasseJump.Frontier.BagTree

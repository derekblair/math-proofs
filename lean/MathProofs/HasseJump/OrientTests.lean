import MathProofs.HasseJump.OrientJoin
import MathProofs.HasseJump.PatternCost

/-! # Polynomial scans for the orientation tests -/
namespace HasseJump.Clique.Slots.Syntax.Orientation
open HasseTreedepth Param

variable {M : CostModel} {A : Type} [Code A]
  {P : A → PosetCode} {U : A → Faces} {B : A → Bool} {X Y : A → ℕ}

theorem pts_digit (b : PTS M B) : PTS M fun a => (B a).toNat :=
  (PTS.cond' b (PTS.const 1) (PTS.const 0)).of_eq fun a => by cases B a <;> rfl

theorem pts_pack {C : A → Label} (c : PTS M C) : PTS M fun a => pack (C a) :=
  (((PTS.const 4).mul c.fst').add ((PTS.const 2).mul (pts_digit c.snd'.fst'))).add
    (pts_digit c.snd'.snd')

private theorem pts_ne (x : PTS M X) (y : PTS M Y) :
    PTS M fun a => decide (X a ≠ Y a) :=
  (PTS.eq' x y).not'.of_eq fun a => by by_cases e : X a = Y a <;> simp [e]

theorem pts_outside {J : Type} [Code J] {L : A → List (ℕ × J)}
    (p : PTS M P) (l : PTS M L) (x : PTS M X) :
    PTS M fun a => outside (P a) (L a) (X a) := by
  have absent : PTS M fun q : A × ℕ =>
      (L q.1).all fun v => decide (v.1 ≠ q.2) :=
    pts_allB (F := fun z : (A × ℕ) × ℕ × J => decide (z.2.1 ≠ z.1.2))
      (pts_up l) (pts_ne PTS.snd.fst' PTS.fst.snd')
  have edge : PTS M fun q : A × ℕ => entry (coverRows (P q.1)) (X q.1) q.2 :=
    pts_entry (pts_up (p.comp pts_coverRows)) (pts_up x) PTS.snd
  exact pts_anyB (PTS.range' (p.comp pts_N)) (absent.and' edge)

theorem pts_faces {L : A → Frame} (p : PTS M P) (b : PTS M B) (l : PTS M L) :
    PTS M fun a => faces (P a) (B a) (L a) :=
  PTS.map₂ (F := fun (a : A) (v : ℕ × ℕ) => (v.1,v.2,B a,outside (P a) (L a) v.1)) l
    (PTS.snd.fst'.pair (PTS.snd.snd'.pair ((pts_up b).pair
      (pts_outside (pts_up p) (pts_up l) PTS.snd.fst'))))

theorem pts_crosses {C : A → Label × Label} (p : PTS M P) (us : PTS M U)
    (c : PTS M C) : PTS M fun a => crosses (P a) (U a) (C a) := by
  have ne := pts_ne (pts_digit c.fst'.snd'.fst') (pts_digit c.snd'.snd'.fst')
  have row : PTS M fun q : A × (ℕ × Label) × (ℕ × Label) => q.2 := PTS.snd
  have i := PTS.eq' (pts_pack row.fst'.snd') (pts_up (pts_pack c.fst'))
  have j := PTS.eq' (pts_pack row.snd'.snd') (pts_up (pts_pack c.snd'))
  have edge := pts_entry (pts_up (p.comp pts_coverRows)) row.fst'.fst' row.snd'.fst'
  exact ne.and' (pts_anyB (PTS.product' us us) (i.and' (j.and' edge)))

theorem pts_live {C : A → Label} (p : PTS M P) (us : PTS M U)
    (c : PTS M C) : PTS M fun a => live (P a) (U a) (C a) := by
  have row : PTS M fun q : A × ℕ × Label => q.2 := PTS.snd
  have eq := PTS.eq' (pts_pack row.snd') (pts_up (pts_pack c))
  have edge := pts_outside (pts_up p) (pts_up us) row.fst'
  exact pts_anyB us (eq.and' edge)

end HasseJump.Clique.Slots.Syntax.Orientation

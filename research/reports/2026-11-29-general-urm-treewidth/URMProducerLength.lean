import URMProducerReader

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open KeyBits URMTreewidth Dense

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}

theorem height_bound (td : NiceTD V) (f : V → Fin (t+1)) :
    height (outline td f) ≤ td.nodeCount := by
  induction td generalizing f with
  | leaf => exact le_rfl
  | introV v c ih => exact Nat.succ_le_succ (ih f)
  | forgetV v c ih =>
    exact Nat.succ_le_succ (ih (Program.restore (c.bag.erase v) f v))
  | introE u v c ih => exact Nat.succ_le_succ (ih f)
  | join l r il ir =>
    exact Nat.succ_le_succ (max_le ((il f).trans (Nat.le_add_right _ _))
      ((ir f).trans (Nat.le_add_left _ _)))

def outlineWidth (t k : ℕ) := 2 + 2*(t+1) + 2*(k+1)

theorem outline_length (td : NiceTD V) (f : V → Fin (t+1)) :
    (outlineBits (outline td f)).length ≤ td.nodeCount * outlineWidth t (vertexLog V) := by
  induction td generalizing f with
  | leaf => simp [outline,outlineBits,NiceTD.nodeCount,outlineWidth] <;> omega
  | introV v c ih =>
    have sub := ih f
    have slot := (f v).isLt
    simp only [outline,outlineBits,List.length_cons,tag_length,NiceTD.nodeCount,add_mul,
      one_mul,outlineWidth] at sub ⊢
    omega
  | forgetV v c ih =>
    let g := Program.restore (c.bag.erase v) f v
    have sub := ih g
    have slot := (g v).isLt
    dsimp only [g] at sub slot
    simp only [outline,outlineBits,List.length_cons,tag_length,NiceTD.nodeCount,add_mul,
      one_mul,outlineWidth] at sub ⊢
    omega
  | introE u v c ih =>
    have sub := ih f
    have first := (f u).isLt
    have second := (f v).isLt
    simp only [outline,outlineBits,List.length_cons,tag_length,List.length_append,List.length_ofFn,
      NiceTD.nodeCount,add_mul,one_mul,outlineWidth] at sub ⊢
    omega
  | join l r il ir =>
    have hl := il f
    have hr := ir f
    simp only [outline,outlineBits,List.length_cons,List.length_append,NiceTD.nodeCount,add_mul,
      one_mul,outlineWidth] at hl hr ⊢
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.height_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.outline_length

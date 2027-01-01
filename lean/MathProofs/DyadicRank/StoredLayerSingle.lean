import MathProofs.DyadicRank.StoredLayerLine

/-! The same table code works on the original input wires and on
a preceding layer's consecutive outputs. Reserve one addition per
input even for the first table. -/
noncomputable section
namespace DyadicRank.StoredLayer
open Batch (bits)
open StoredNet (Layout table flatten weight)
open StoredNumber (Reg)
open StoredSink (State)
open Tape (Formula)
variable {I O : Type} [Layout I] [Layout O]

omit [Layout I] in
theorem table_width (a : O → Formula I) : span O ≤ (table a).cost := by
  have h := StoredNet.length_le (flatten a)
  have he : (flatten a).length = span O := by rw [flatten,List.length_ofFn]
  rw [he] at h
  exact h

def single (a : O → Formula I) : Line (table a) 1 where
  width := table_width a
  pass := by
    intro n p k t A j D s f m x hm hd _ hs
    have hm' := (top_le j n p k hd).trans hm
    let y := run A j s f (flatten a) m hm' x
    let z : Result t := ⟨y.1,y.2.1,s,y.2.2.2.1,y.2.2.2.2+span I*bits (k+1)⟩
    have h := table_spec A f a hm' hs x
    obtain ⟨he,_,_,hc,hf⟩ := h []
    refine ⟨z,he.widen le_rfl (top_le j n p k hd),fun u => (h u).2.1,fun _ => rfl,
      (Nat.add_le_add_left (table_width a) s).trans_eq hc.symm,hc,?_⟩
    let R := rate j n p k D
    have hu := (Nat.add_le_add_right hf (span I*bits (k+1))).trans
      (bound_le j n p k (table a).cost hd)
    have hv := Nat.mul_le_mul_right R (table_width a)
    refine (Nat.add_le_add hu hv).trans_eq ?_
    change (span I+(table a).cost+1)*R+(table a).cost*R =
      (span I+2*(table a).cost+1)*R
    ring

end DyadicRank.StoredLayer

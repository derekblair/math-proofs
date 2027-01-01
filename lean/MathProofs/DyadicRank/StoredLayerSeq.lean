import MathProofs.DyadicRank.StoredLayerConnect

/-! Run the first line, reuse its bank, then run the second.
The intermediate output credit covers the new map. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (Layout Net)
variable {I J O : Type} [Layout I] [Layout J] [Layout O]
  {a : Net I J} {b : Net J O} {r u : ℕ}

set_option maxHeartbeats 1600000 in
def Line.seq (v : Line a r) (w : Line b u) : Line (a.seq b) (r+u) where
  width := w.width.trans (Nat.le_add_left _ _)
  pass := by
    intro n p k t A j D s f m x hm hd hc hs
    rw [Net.seq_cost] at hc hs
    have ha : s+a.cost ≤ k+1 := by omega
    let y := v.pass A j D s f m x hm hd (by omega) ha
    have hy := y.property
    have hD : span J ≤ D := v.width.trans (by omega)
    have he := hy.cursor
    let g := connect (J := J) n p k y.val.base
    let z := w.pass A j D y.val.next g y.val.mem y.val.sink
      (hm.trans_eq hy.edit.size.symm) hD (by omega) (by rw [he]; omega)
    have hz := z.property
    let out : Result t := ⟨z.val.mem,z.val.sink,z.val.base,z.val.next,y.val.fee+z.val.fee⟩
    refine ⟨out,hy.edit.trans hz.edit,?_,?_,hz.fits,?_,join_fee hy.budget hz.budget⟩
    · intro code
      dsimp only [Net.seq,out]
      rw [hy.sound]
      have h := hz.sound code
      dsimp only [g] at h
      conv at h => lhs; rw [he,connect_eq hy ha]
      exact h
    · intro o
      refine (hz.names o).trans ?_
      change y.val.next+b.pos o = s+(a.cost+b.pos o)
      rw [he,Nat.add_assoc]
    · refine hz.cursor.trans ?_
      change y.val.next+b.cost = s+(a.cost+b.cost)
      rw [he,Nat.add_assoc]

end DyadicRank.StoredLayer

import MathProofs.DyadicRank.StoredLayerFlow
import MathProofs.DyadicRank.StoredNetBind

/-! Join two stages at the actual frontier. A bound table retains
direct access to the incoming names as well. In the rectangle
application these incoming names are the original sites. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (Layout Net)
open StoredNumber (Reg)
open StoredJet (Site)
open Tape.Formula (slot)
variable {I J O : Type} [Layout J] [Layout O] {a : Net I J}
  {r u A s n p k t : ℕ} {f : I → Reg n p k} {x : StoredSink.State t} {z : Exit t}

theorem Trace.connect_eq (h : Trace a r A s f x z) (hs : s+a.cost ≤ k+1) :
    connect (J := J) n p k z.base = fun i => slot (Site n p) k (s+a.pos i) := by
  funext i
  have hi : (Layout.number i).val < span J := (Layout.number i).isLt
  have hv := h.fits.trans_eq h.cursor
  have hb : z.base+(Layout.number i).val ≤ k+1 := by omega
  simp only [connect,advance_eq hb,h.names]

theorem flow_add {x y c d R : ℕ}
    (h : x ≤ (c+r)*R) (g : y ≤ (d+u)*R) :
    x+y ≤ (c+d+(r+u))*R :=
  (Nat.add_le_add h g).trans_eq (by ring)

def Flow.reserve (v : Flow a r) (hr : r ≤ u) : Flow a u where
  width := v.width
  pass := by
    intro n p k t A s f x hs
    let y := v.pass A s f x hs
    have h := y.property
    exact ⟨y.val,h.sound,h.names,h.fits,h.cursor,
      h.budget.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left hr _))⟩

set_option maxHeartbeats 1200000 in
def Flow.seq {b : Net J O} (v : Flow a r) (w : Flow b u) : Flow (a.seq b) (r+u) where
  width := w.width.trans (Nat.le_add_left _ _)
  pass := by
    intro n p k t A s f x hs
    rw [Net.seq_cost] at hs
    have ha : s+a.cost ≤ k+1 := by omega
    let y := v.pass A s f x ha
    have hy := y.property
    let g := connect (J := J) n p k y.val.base
    let z := w.pass A y.val.next g y.val.sink (by rw [hy.cursor]; omega)
    have hz := z.property
    let out : Exit t := ⟨z.val.sink,z.val.base,z.val.next,y.val.fee+z.val.fee⟩
    refine ⟨out,?_,?_,hz.fits,?_,flow_add hy.budget hz.budget⟩
    · intro code
      dsimp only [Net.seq,out]
      rw [hy.sound]
      have h := hz.sound code
      dsimp only [g] at h
      conv at h => lhs; rw [hy.cursor,hy.connect_eq ha]
      exact h
    · intro o
      refine (hz.names o).trans ?_
      change y.val.next+b.pos o = s+(a.cost+b.pos o)
      rw [hy.cursor,Nat.add_assoc]
    · refine hz.cursor.trans ?_
      change y.val.next+b.cost = s+(a.cost+b.cost)
      rw [hy.cursor,Nat.add_assoc]

set_option maxHeartbeats 1200000 in
def Flow.bind {b : Net (I ⊕ J) O} (v : Flow a r) (w : Flow b u) :
    Flow (a.bind b) (r+u) where
  width := w.width.trans (Nat.le_add_left _ _)
  pass := by
    intro n p k t A s f x hs
    rw [Net.bind_cost] at hs
    have ha : s+a.cost ≤ k+1 := by omega
    let y := v.pass A s f x ha
    have hy := y.property
    let g := Sum.elim f (connect (J := J) n p k y.val.base)
    let z := w.pass A y.val.next g y.val.sink (by rw [hy.cursor]; omega)
    have hz := z.property
    let out : Exit t := ⟨z.val.sink,z.val.base,z.val.next,y.val.fee+z.val.fee⟩
    refine ⟨out,?_,?_,hz.fits,?_,flow_add hy.budget hz.budget⟩
    · intro code
      dsimp only [Net.bind,out]
      rw [hy.sound]
      have h := hz.sound code
      dsimp only [g] at h
      conv at h => lhs; rw [hy.cursor,hy.connect_eq ha]
      exact h
    · intro o
      refine (hz.names o).trans ?_
      change y.val.next+b.pos o = s+(a.cost+b.pos o)
      rw [hy.cursor,Nat.add_assoc]
    · refine hz.cursor.trans ?_
      change y.val.next+b.cost = s+(a.cost+b.cost)
      rw [hy.cursor,Nat.add_assoc]

end DyadicRank.StoredLayer

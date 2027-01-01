import MathProofs.DyadicRank.StoredLayerSplice
import MathProofs.DyadicRank.StoredNetBoth

/-! Both branches read the same names. Keep the first base during
the second traversal, then use one side bit and one local number
at each copy. The two vectors need not be adjacent. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (Layout Net)
open StoredJet (Site)
open Tape.Formula (slot)
variable {I J K O : Type} [Layout J] [Layout K] [Layout O]
  {a : Net I J} {b : Net I K} {c : Net (J ⊕ K) O} {r u v : ℕ}

set_option maxHeartbeats 1600000 in
def Flow.fork (l : Flow a r) (h : Flow b u) (w : Flow c v) :
    Flow ((a.both b).seq c) (r+u+v) where
  width := w.width.trans (Nat.le_add_left _ _)
  pass := by
    intro n p k t A s f x hs
    rw [Net.seq_cost,Net.both_cost] at hs
    have ha : s+a.cost ≤ k+1 := by omega
    let y := l.pass A s f x ha
    have hy := y.property
    have hb : y.val.next+b.cost ≤ k+1 := by rw [hy.cursor]; omega
    let z := h.pass A y.val.next f y.val.sink hb
    have hz := z.property
    have he : z.val.next = s+(a.both b).cost := by
      rw [hz.cursor,hy.cursor,Net.both_cost,Nat.add_assoc]
    let g := Sum.elim (connect (J := J) n p k y.val.base) (connect (J := K) n p k z.val.base)
    have hg : g = fun i => slot (Site n p) k (s+(a.both b).pos i) := by
      dsimp only [g]
      rw [hy.connect_eq ha,hz.connect_eq hb,hy.cursor]
      funext i
      cases i with
      | inl _ => rfl
      | inr j =>
        change slot (Site n p) k (s+a.cost+b.pos j) = slot (Site n p) k (s+(a.cost+b.pos j))
        rw [Nat.add_assoc]
    let d := w.pass A z.val.next g z.val.sink (by rw [he,Net.both_cost]; omega)
    have hd := d.property
    let out : Exit t := ⟨d.val.sink,d.val.base,d.val.next,y.val.fee+z.val.fee+d.val.fee⟩
    refine ⟨out,?_,?_,hd.fits,?_,flow_add (flow_add hy.budget hz.budget) hd.budget⟩
    · intro code
      have hright := hz.sound
      conv at hright => intro code'; lhs; rw [hy.cursor]
      have hlast := hd.sound code
      conv at hlast => lhs; rw [he,hg]
      dsimp only [Net.seq,Net.both,out]
      rw [hy.sound,hright]
      exact hlast
    · intro o
      refine (hd.names o).trans ?_
      change z.val.next+c.pos o = s+((a.both b).cost+c.pos o)
      rw [he,Nat.add_assoc]
    · refine hd.cursor.trans ?_
      change z.val.next+c.cost = s+((a.both b).cost+c.cost)
      rw [he,Nat.add_assoc]

end DyadicRank.StoredLayer

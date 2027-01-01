import MathProofs.DyadicRank.StoredLayerSingle

/-! Form the next map directly from the absolute output base
returned by a pass. Neither the height of the composition nor a
chain of position functions enters this calculation. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (Layout Net)
open StoredNumber (Reg)
open StoredJet (Site)
open Tape.Formula (slot)
variable {I J : Type} [Layout I] [Layout J] {a : Net I J}
  {r A j D s n p k t : ℕ} {f : I → Reg n p k}
  {m : Sieve.Pinned.Discovery.Bitmap.Slab.Bank} {x : StoredSink.State t} {z : Result t}

def connect (n p k b : ℕ) (i : J) : Reg n p k :=
  slot (Site n p) k (advance k b (Layout.number i).val).1

theorem connect_eq (h : Spec a r A j D s f m x z) (hs : s+a.cost ≤ k+1) :
    connect (J := J) n p k z.base = fun i => slot (Site n p) k (s+a.pos i) := by
  funext i
  have hi : (Layout.number i).val < span J := (Layout.number i).isLt
  have hv := h.fits.trans_eq h.cursor
  have hb : z.base+(Layout.number i).val ≤ k+1 := by omega
  simp only [connect,advance_eq hb,h.names]

theorem join_fee {d e g c l u v w R : ℕ}
    (h : u+e*R ≤ (d+2*c+r)*R) (h' : v+g*R ≤ (e+2*l+w)*R) :
    u+v+g*R ≤ (d+2*(c+l)+(r+w))*R := by
  have he : (d+2*c+r)*R+(e+2*l+w)*R = (d+2*(c+l)+(r+w))*R+e*R := by ring
  have ht := (Nat.add_le_add h h').trans_eq he
  omega

end DyadicRank.StoredLayer

import MathProofs.DyadicRank.MomentFastVote

/-! Leave the input incidence term linear in r. Only the rows and
directory cells need the larger common factor. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse
open MomentGrid (rankScale scale_pos)
variable {r p : ℕ}

def nodeRow (n w r : ℕ) :=
  2*arcRate n w 1 + (height n+1)*voteRow n r + divisorRow n r + rowBits n 1

theorem arc_split (n w r : ℕ) : arcRate n w r = r*arcRate n w 1 := by
  unfold arcRate
  ring

theorem node_scale (n w : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    rowRate n w r ≤ rankScale r p * nodeRow n w r := by
  have h := rank_le_scale hr hp
  have ha := (arc_split n w r).trans_le (Nat.mul_le_mul_right _ h)
  have hb := Nat.add_le_add (Nat.le_mul_of_pos_left (height n) (scale_pos hr hp))
    (Nat.mul_le_mul_right (bits (limit (Fin n))) h)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 ha)
    (Nat.mul_le_mul_left (height n+1) (vote_scale n hr hp))) (divisor_scale n hr hp))
    hb).trans_eq ?_
  dsimp only [nodeRow,rowBits]
  ring

def headerRow (n w r : ℕ) :=
  Bits.boardBudget (Fin n) 0 + ((Nat.clog 2 (r+1)+Nat.clog 2 (limit (Fin n)))*2+2) + traffic w

theorem header_scale (n w : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    fixedFee n r + traffic w ≤ rankScale r p * headerRow n w r := by
  have ht := scale_pos hr hp
  have hg : r+1 ≤ 2*rankScale r p := by have := rank_le_scale hr hp; omega
  have hs := Nat.mul_le_mul_left (Nat.clog 2 (r+1)+Nat.clog 2 (limit (Fin n))) hg
  have hc := Nat.le_mul_of_pos_left 1 ht
  refine (Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left (Bits.boardBudget (Fin n) 0) ht)
    (Nat.add_le_add (Nat.add_le_add hs hc) hc)) (Nat.le_mul_of_pos_left (traffic w) ht)).trans_eq ?_
  unfold headerRow
  ring

def treeRow (n w r : ℕ) := height n * nodeRow n w r + 4*headerRow n w r

theorem tree_rows (n w e : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    treeFee n w r (height n) n e ≤
      e*r*arcRate n w 1 + (n+1)*rankScale r p * treeRow n w r := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (height n) (Nat.le_succ n)) (node_scale n w hr hp)
  have hd := Nat.mul_le_mul (directory_bound_linear n) (header_scale n w hr hp)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left e (arc_split n w r).le) hm)
    hd).trans_eq ?_
  unfold treeRow
  rw [Nat.succ_eq_add_one]
  ring

end DyadicRank.Cache.Slots.Deferred.Direct

import MathProofs.DyadicRank.StoredArenaZeroBanks

/-! Zero initialization has the same total bank size as copying.
It saves one addressed read per bit. Array reservation and the
calculation of the eight layout parameters are outside both fees. -/
noncomputable section
namespace DyadicRank.StoredArena
open Batch (bits)
open StoredOrder (off)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)

theorem fresh_size (n e p b r L B : ℕ) :
    let z := fresh n e p b r L B
    (z.list.map Array.size).sum = capacity n e p b r L B ∧
      (join z.list).size = capacity n e p b r L B := by
  obtain ⟨_,hs,hj,_⟩ := fresh_layout n e p b r L B
  dsimp only
  rw [hs,hj,Array.size_replicate]
  exact ⟨rfl,rfl⟩

theorem fresh_zero (n e p b r L B : ℕ) (a : Bank)
    (ha : a ∈ (fresh n e p b r L B).list) (i : ℕ) (hi : i < a.size) :
    a[i] = off := by
  rw [(fresh_layout n e p b r L B).1,blanks] at ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact Array.getElem_replicate hi

theorem fresh_saving (n e p b r L B : ℕ) :
    let H := capacity n e p b r L B
    freshPrice n e p b r L B + H*(bits H+2) = price n e p b r L B := by
  intro H
  have hs : bitFee (bits H) = zeroFee (bits H)+(bits H+2) := by
    unfold bitFee zeroFee
    omega
  change H*zeroFee (bits H)+8*(bits H+1)+H*(bits H+2) = H*bitFee (bits H)+8*(bits H+1)
  rw [hs,Nat.mul_add H (zeroFee (bits H)),Nat.add_right_comm]

theorem freshPrice_le (n e p b r L B : ℕ) :
    freshPrice n e p b r L B ≤ price n e p b r L B :=
  (Nat.le_add_right _ _).trans_eq (fresh_saving n e p b r L B)

theorem fresh_spec (n e p b r L B : ℕ) :
    let z := fresh n e p b r L B
    StoredPath.Fits (n+n) (e+2*n) z.space ∧ StoredDispatch.Ready (n+n) b r z.work ∧
      StoredSource.ready n p b L z.source ∧
      0+(2+p)*n*StoredFast.oddWide 2 B ≤ z.scratch.size ∧
      z.cost = freshPrice n e p b r L B := by
  obtain ⟨_,hs,_,hc⟩ := fresh_layout n e p b r L B
  simp only [Banks.list,lengths,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hs
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hs
  exact ⟨⟨h₁.ge,h₂.ge⟩,⟨h₃.ge,h₄.ge⟩,⟨h₅.ge,h₆.ge,h₇.ge⟩,
    (Nat.zero_add _).trans_le h₈.ge,hc⟩

end DyadicRank.StoredArena

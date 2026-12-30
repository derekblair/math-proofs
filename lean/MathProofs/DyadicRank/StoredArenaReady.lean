import MathProofs.DyadicRank.StoredArenaBanks

/-! One capacity inequality supplies all eight local bounds. The
recovery pass starts at offset zero in its own bank. -/
noncomputable section
namespace DyadicRank.StoredArena
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n e p b r L B : ℕ} {d : Bank}

theorem capacity_eq (n e p b r L B : ℕ) :
    capacity n e p b r L B =
      StoredPath.dataEnd (n+n) (e+2*n) + StoredPath.rootEnd (n+n) (e+2*n) +
      StoredDispatch.area (n+n) b r + 2*r*StoredDispatch.addr b r +
      StoredSource.capacity n p L + StoredFile.capacity n p b L +
      StoredBatch.Packed.space n p b L + (2+p)*n*StoredFast.oddWide 2 B := by
  simp only [capacity,lengths,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

theorem prepare_size (hd : capacity n e p b r L B ≤ d.size) :
    let z := prepare n e p b r L B d
    (z.list.map Array.size).sum = capacity n e p b r L B ∧
      (join z.list).size = capacity n e p b r L B := by
  obtain ⟨hl,hs,_⟩ := prepare_layout hd
  dsimp only
  unfold capacity at hd
  rw [hs,hl,join_chunks,Nat.zero_add,Array.size_extract_of_le hd,Nat.sub_zero]
  exact ⟨rfl,rfl⟩

theorem prepare_spec (hd : capacity n e p b r L B ≤ d.size) :
    let z := prepare n e p b r L B d
    StoredPath.Fits (n+n) (e+2*n) z.space ∧ StoredDispatch.Ready (n+n) b r z.work ∧
      StoredSource.ready n p b L z.source ∧
      0+(2+p)*n*StoredFast.oddWide 2 B ≤ z.scratch.size ∧ z.cost = price n e p b r L B := by
  obtain ⟨_,hs,_,hc⟩ := prepare_layout hd
  simp only [Banks.list,lengths,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hs
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hs
  exact ⟨⟨h₁.ge,h₂.ge⟩,⟨h₃.ge,h₄.ge⟩,⟨h₅.ge,h₆.ge,h₇.ge⟩,
    (Nat.zero_add _).trans_le h₈.ge,hc⟩

end DyadicRank.StoredArena

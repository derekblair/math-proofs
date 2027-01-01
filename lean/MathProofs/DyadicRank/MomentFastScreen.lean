import MathProofs.DyadicRank.MomentFastTable

/-! Use the framed tree for prime screening. All logarithms here are
taken at public upper bounds, independent of the actual divisors. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse
variable {n L D k t : ℕ}

def dividerRow (n L t : ℕ) :=
  let x := massRow n L t
  187200*x*(Nat.clog 2 (36*((n+1)*x))+2)^2 + 3044*x

theorem divider_rows (hd : Nat.clog 2 D ≤ L*n) (hk : k ≤ t) :
    Newton.framedRate Fermat.framedRate
      (Batch.bits D + 2*PrimeTable.tableBits (PrimeTable.limitFor D k)) ≤
      (n+1)*dividerRow n L t := by
  refine ((Newton.framedRate_spec Fermat.framedRate_spec).mono (operand_rows hd hk)).trans_eq ?_
  rw [Fermat.framed_rate_eq]
  dsimp only [dividerRow]
  ring

def screenRow (n L t : ℕ) :=
  let N := tableCap n L t
  2*PrimeTable.width N*((Nat.clog 2 N+2)*tableRow n L t) +
    (8*Nat.clog 2 (N+1)+43)*dividerRow n L t

theorem screen_rows (hd : Nat.clog 2 D ≤ L*n) (hk : k ≤ t) :
    (PrimeTable.framedTree.run D k).2 ≤ (n+1)*screenRow n L t := by
  let N := PrimeTable.limitFor D k
  have hN : N ≤ tableCap n L t := PrimeTable.monotone (Nat.add_le_add hk hd)
  have hw : PrimeTable.width N ≤ PrimeTable.width (tableCap n L t) :=
    Nat.clog_mono_right 2 (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hN)))
  have hs := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw)
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.clog_mono_right 2 hN) 2)
      (hN.trans (candidates_rows n L t)))
  have hf := Nat.add_le_add_right
    (Nat.mul_le_mul_left 8 (Nat.clog_mono_right 2 (Nat.succ_le_succ hN))) 43
  refine (PrimeTable.framed_spec D k).2.trans
    ((Nat.add_le_add hs (Nat.mul_le_mul hf (divider_rows hd hk))).trans_eq ?_)
  dsimp only [screenRow]
  ring

theorem boards_screen_rows (o : Order (Fin n)) (N : Input n) (M m : ℕ) :
    let D := divisors (depth o) o.vertices (boards 0 o (restore n (Arena.compile o N)))
    (PrimeTable.framedTree.run D (Radix.requests (WordSieve.bound n M m))).2 ≤
      (n+1)*screenRow n (height n * perRow (Fin n)) (WordSieve.rounds n M m) := by
  intro D
  have hd : Nat.clog 2 D ≤ height n * perRow (Fin n) * n := by
    simpa only [length_eq,depth_eq] using! (capture_bounds 0 (compiled o N).1.tree).2
  exact screen_rows hd (WordSieve.rounds_le n M m)

end DyadicRank.Cache.Slots.Deferred.Direct

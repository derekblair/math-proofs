import MathProofs.DyadicRank.MomentTwinValue
import MathProofs.DyadicRank.SegmentBounds
import MathProofs.DyadicRank.ProgramStorage

/-! Use the old capacity formulas with two additional roles for
the collision recursion. No new input coordinates are introduced. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Finset Tape.Formula Tape.Ram Sieve.Pinned
variable {n : ℕ}

theorem Plan.row_bound (P : Plan n) (p : ℕ) (t : Pair n) (i : Fin (p+2)) (a : Fin n) :
    let f := rows (P.first p t) (P.last p t) (P.mid p t) i a
    f.peak ≤ 0 ∧ f.size ≤ 2 := by
  cases i using Fin.cases with
  | zero =>
    simp only [rows,Fin.cons_zero,Plan.first]
    split <;> simp [peak,size]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      simp only [rows,Fin.cons_succ,Fin.cons_zero,Plan.last]
      split <;> simp [peak,size]
    | succ j =>
      simp only [rows,Fin.cons_succ,Plan.mid]
      split <;> simp [peak,size]

theorem Plan.part_bound (P : Plan n) (p : ℕ) (t : Pair n) :
    (P.part p t).peak ≤ 3*(p+2) ∧ (P.part p t).size ≤ (n+1)*factor (p+2) 2 := by
  let f := rows (P.first p t) (P.last p t) (P.mid p t)
  have hp := peak_inject univ (p+2) 0 f (fun i a => (P.row_bound p t i a).1)
  have hs := size_inject univ (p+2) 2 f (fun i a => (P.row_bound p t i a).2)
  rw [Nat.zero_add] at hp
  rw [card_univ,Fintype.card_fin] at hs
  exact ⟨hp,hs⟩

abbrev Bank (n p b : ℕ) := Store (File (Role p × Fin n) (3*(p+2))) b

theorem address_le (n p : ℕ) :
    addrBits (File (Role p × Fin n) (3*(p+2))) ≤ regWidth n (p+2) := by
  unfold addrBits regWidth
  apply Nat.clog_mono_right
  simp only [File,Role,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,cells]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

def start (n p b : ℕ) : Bank n p b × ℕ :=
  newStore (File (Role p × Fin n) (3*(p+2))) b
    (⟨depthLimit n (p+2),(addresses n (p+2)).2⟩ : Arena.Word (stackWidth n (p+2)))

def opening (n p b : ℕ) :=
  let L := stackWidth n (p+2)
  depthLimit n (p+2)*initRate b (regWidth n (p+2)) L + (L+1)

theorem start_spec (n p b : ℕ) :
    (start n p b).1.size = depthLimit n (p+2) ∧ (start n p b).2 ≤ opening n p b := by
  let d : Arena.Word (stackWidth n (p+2)) := ⟨depthLimit n (p+2),(addresses n (p+2)).2⟩
  obtain ⟨hs,hc⟩ := newStore_spec (File (Role p × Fin n) (3*(p+2))) b d
  refine ⟨hs,hc.trans_le ?_⟩
  have ha := address_le n p
  dsimp only [d,opening,initRate,framePort,frameBits,Cache.Slots.transfer]
  gcongr

end DyadicRank.MomentTwin

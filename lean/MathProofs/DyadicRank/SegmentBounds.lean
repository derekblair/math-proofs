import MathProofs.DyadicRank.PairBounds
import MathProofs.DyadicRank.SegmentSum

/-! Dimension the two register files and the reusable stack by the
largest possible single pair. Total traffic depends on the sum of the
lengths of the retained segments, not on the reservation per pair. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Finset Tape.Formula Tape.Ram Cache.Slots Cache.Slots.Deferred
variable {n p : ℕ}

def cells (n p : ℕ) := (2+p)*n + (3*p+2)
def depthLimit (n p : ℕ) := (n+1)*coefficient p
def regWidth (n p : ℕ) := Nat.clog 2 (cells n p)
def stackWidth (n p : ℕ) := cursorWidth (depthLimit n p)

abbrev PairFile (n p : ℕ) := File (Role p × Fin n) (3*p+1)
abbrev PairStore (n p b : ℕ) := Store (PairFile n p) b

theorem cells_eq (n p : ℕ) : Fintype.card (PairFile n p) = cells n p := by
  simp only [PairFile,File,Role,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,cells]

theorem addrBits_eq (n p : ℕ) : addrBits (PairFile n p) = regWidth n p := by
  rw [addrBits,cells_eq,regWidth]

theorem addresses (n p : ℕ) :
    (∀ i : PairFile n p, (Fintype.equivFin (PairFile n p) i).val < 2^regWidth n p) ∧
      depthLimit n p < 2^stackWidth n p := by
  refine ⟨fun i => (Fintype.equivFin (PairFile n p) i).isLt.trans_le ?_,
    Nat.le_pow_clog (by decide : 1 < 2) (depthLimit n p+1)⟩
  rw [cells_eq]
  exact Nat.le_pow_clog (by decide) _

def segmentBits (n p b : ℕ) :=
  2*cells n p*b + depthLimit n p * frameBits b (regWidth n p) + stackWidth n p

theorem segment_dims (N : Fin n → List (Fin n)) (p : ℕ) (t : Fin n × Fin n) :
    (pairFormula N p t).peak ≤ 3*p+1 ∧ (pairFormula N p t).size ≤ depthLimit n p := by
  let s := allowed N t.1 t.2
  have hp := peak_inject s p 0 (middleInputs n p) (fun _ _ => le_rfl)
  have hl := size_inject s p 2 (middleInputs n p) (fun _ _ => le_rfl)
  have hs : s.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ s
  have he := Nat.mul_le_mul_right (coefficient p) (Nat.succ_le_succ hs)
  refine ⟨?_,le_trans ?_ he⟩
  · simp only [pairFormula,peak]
    dsimp only [s] at hp
    omega
  · simp only [pairFormula,size,coefficient,Nat.mul_add]
    dsimp only [s] at hl ⊢
    omega

def steps (N : Fin n → List (Fin n)) (p : ℕ) :=
  ∑ t ∈ eligible N p, (pairFormula N p t).size

theorem steps_eq (N : Fin n → List (Fin n)) (p : ℕ) :
    (circuit N p).size = 1 + (steps N p + (eligible N p).card) := by
  rw [circuit,size_gather,sum_add_distrib]
  simp [steps]

theorem steps_le (N : Fin n → List (Fin n)) (p : ℕ) :
    steps N p + (eligible N p).card ≤ volume N p * coefficient p := by
  have h := circuit_size N p
  rw [steps_eq] at h
  exact Nat.le_of_add_le_add_left h

theorem steps_degree (N : Fin n → List (Fin n)) (hp : 0 < p) :
    steps N p + (eligible N p).card ≤ 2*walks N * coefficient p :=
  (steps_le N p).trans (Nat.mul_le_mul_right _ (volume_degree N hp))

def segmentFee (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :=
  let a := regWidth n p
  let L := stackWidth n p
  steps N p * stepRate b a L + (eligible N p).card * (transfer a b+L+3) + 1

theorem segmentFee_eq (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :
    sumFee b (regWidth n p) (stackWidth n p) (pairFormula N p) (eligible N p) =
      segmentFee b N p := by
  simp only [sumFee,partFee,segmentFee,steps,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    Finset.sum_mul]
  ring

end DyadicRank.Sieve.Pinned

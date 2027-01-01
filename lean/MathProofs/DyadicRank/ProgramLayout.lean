import MathProofs.DyadicRank.ProgramStorage
import MathProofs.DyadicRank.ProgramFeed

/-! The measured program capacity is minimal for this layout. It is
bounded by the fixed reservation and strictly below the old tape length,
even when there are no retained pairs. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Finset Tape.Ram
variable {n p b : ℕ}

def programDepth (N : Fin n → List (Fin n)) (p : ℕ) :=
  room (pairFormula N p) (eligible N p).toList

theorem programDepth_iff (N : Fin n → List (Fin n)) (p d : ℕ) :
    programDepth N p ≤ d ↔ ∀ t ∈ eligible N p, (pairFormula N p t).size < d := by
  simp only [programDepth,room_iff,mem_toList]

theorem programDepth_le (N : Fin n → List (Fin n)) (p : ℕ) :
    programDepth N p ≤ depthLimit n p :=
  (programDepth_iff N p _).mpr fun t _ => segment_room N p t

theorem programDepth_steps (N : Fin n → List (Fin n)) (p : ℕ) :
    programDepth N p ≤ steps N p + (eligible N p).card := by
  have h := room_le_sum (pairFormula N p) (eligible N p).toList
  rw [sum_map_toList,sum_add_distrib] at h
  simpa [programDepth,steps] using h

theorem programDepth_lt (N : Fin n → List (Fin n)) (p : ℕ) :
    programDepth N p < (circuit N p).size := by
  rw [steps_eq]
  have h := programDepth_steps N p
  omega

def programBits (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :=
  2*cells n p*b + programDepth N p * frameBits b (regWidth n p) + stackWidth n p

theorem programBits_le (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :
    programBits b N p ≤ segmentBits n p b :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (programDepth_le N p)) _) _

theorem program_space (N : Fin n → List (Fin n)) {q : ℕ} {x v : Role p × Fin n → ZMod q}
    {s : Work (Role p × Fin n) (3*p+1) b} (hs : Ready (programDepth N p) x v s) :
    (s.primal.size+s.adj.size)*b + s.mem.size*frameBits b (addrBits (PairFile n p)) +
      stackWidth n p = programBits b N p := by
  obtain ⟨hp,ha,hm⟩ := hs.sizes
  have hc : s.primal.size = cells n p := hp.trans (by
    simp only [cells,Role,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin])
  rw [ha,hc,hm,addrBits_eq,programBits,two_mul]

def measureFee (N : Fin n → List (Fin n)) (p : ℕ) :=
  let L := stackWidth n p
  1 + (steps N p + (eligible N p).card)*L + (eligible N p).card*(2*(L+1)+1)

def setupFee (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :=
  let L := stackWidth n p
  measureFee N p + (programDepth N p * initRate b (regWidth n p) L + (L+1))

def prepareStore (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :=
  let u := measureParts (stackWidth n p) (pairFormula N p) (eligible N p).toList
  let v := newStore (PairFile n p) b u.1
  (v.1,u.2+v.2)

theorem measureFee_eq (N : Fin n → List (Fin n)) (p : ℕ) :
    let u := measureParts (stackWidth n p) (pairFormula N p) (eligible N p).toList
    u.1.val = programDepth N p ∧ u.2 = measureFee N p := by
  have hd := (programDepth_le N p).trans_lt (addresses n p).2
  obtain ⟨hu,hc⟩ := measureParts_spec (pairFormula N p) (eligible N p).toList
    (L := stackWidth n p) hd
  refine ⟨hu,hc.trans ?_⟩
  rw [sum_map_toList,sum_add_distrib,← Finset.sum_mul,sum_add_distrib]
  simp [measureFee,steps,add_assoc]

theorem prepareStore_spec (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :
    (prepareStore b N p).1.size = programDepth N p ∧
      (prepareStore b N p).2 = setupFee b N p := by
  obtain ⟨hu,hc⟩ := measureFee_eq N p
  let u := measureParts (stackWidth n p) (pairFormula N p) (eligible N p).toList
  obtain ⟨hv,ht⟩ := newStore_spec (PairFile n p) b u.1
  refine ⟨hv.trans hu,congrArg₂ Nat.add hc ?_⟩
  rw [ht,addrBits_eq]
  exact congrArg (fun r => r * initRate b (regWidth n p) (stackWidth n p) +
    (stackWidth n p+1)) hu

end DyadicRank.Sieve.Pinned

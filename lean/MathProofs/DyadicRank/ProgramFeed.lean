import MathProofs.DyadicRank.ProgramSweep
import MathProofs.DyadicRank.SegmentFeed

/-! A single decrement supplies the negative unit for all formulas at
one prime. The boundary includes two transfers of the stop record. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Finset Tape.Ram
variable {n p b M d : ℕ}

def programBody (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :=
  let a := regWidth n p
  let L := stackWidth n p
  steps N p * deliveredRate b a L + (eligible N p).card * (boundary b a L + 1) + 1

def pairPrice (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) (t : Fin n × Fin n) :=
  let a := addrBits (PairFile n p)
  let L := stackWidth n p
  (pairFormula N p t).size * deliveredRate b a L + boundary b a L

theorem programBody_eq (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :
    (∑ t ∈ eligible N p, (pairPrice b N p t + 1)) + 1 = programBody b N p := by
  simp only [pairPrice,addrBits_eq,programBody,steps,sum_add_distrib,sum_const,
    Nat.nsmul_eq_mul,Finset.sum_mul]
  ring

theorem programBody_extra (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :
    let L := stackWidth n p
    let r := framePort b (regWidth n p) L
    programBody b N p = segmentFee b N p + steps N p * (2*r+L+2) +
      (eligible N p).card * (2*r) := by
  simp only [programBody,segmentFee,deliveredRate,boundary,writeRate]
  ring

theorem programBody_le (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :
    programBody b N p ≤ volume N p * coefficient p *
      deliveredRate b (regWidth n p) (stackWidth n p) + 1 := by
  let a := regWidth n p
  let L := stackWidth n p
  have h := Nat.mul_le_mul_right (deliveredRate b a L) (steps_le N p)
  rw [Nat.add_mul] at h
  exact Nat.succ_le_succ ((Nat.add_le_add_left
    (Nat.mul_le_mul_left (eligible N p).card (boundary_le b a L))
    (steps N p * deliveredRate b a L)).trans h)

theorem programBody_degree (b : ℕ) (N : Fin n → List (Fin n)) (hp : 0 < p) :
    programBody b N p ≤ 2*walks N * coefficient p *
      deliveredRate b (regWidth n p) (stackWidth n p) + 1 :=
  (programBody_le b N p).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (volume_degree N hp))))

def runProgram (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) : PairSweep n p b :=
  fun q x m =>
    let z := prepareMinus b q
    let u := runParts (fun t => deliver q (stackWidth n p) z.1 (pairFormula N p t))
      (eligible N p).toList (beginRun x m)
    (u.1,z.2+u.2)

set_option maxHeartbeats 800000 in
theorem runProgram_spec {q : ℕ} [Fact q.Prime] (hq : q ≤ 2^b)
    (N : Fin n → List (Fin n)) (p : ℕ) (x : Role p × Fin n → ZMod q)
    (hd : d < 2^stackWidth n p) (he : ∀ t ∈ eligible N p, (pairFormula N p t).size < d)
    {m : PairStore n p b} (hm : m.size = d) :
    let z := runProgram b N p q (Tape.Words.regs x) m
    Ready d x ((circuit N p).all x).1 z.1 ∧
      z.2 ≤ b+2+programBody b N p := by
  have hn := prepareMinus_spec hq
  let step := fun t => deliver (k := 3*p+1) q (stackWidth n p) (prepareMinus b q).1
    (pairFormula N p t)
  have hf (t : Fin n × Fin n) (ht : t ∈ eligible N p) :
      AddsPart d x (pairFormula N p t) (step t) (pairPrice b N p t) := by
    intro v s hs
    exact deliver_spec hq hn.1 (stackWidth n p) hd (pairFormula N p t)
      (segment_dims N p t).1 (he t ht) (segment_alphabet N p t) hs
  have h := runParts_gather hq (pairFormula N p) step (pairPrice b N p)
    (eligible N p) x hf (m := m) hm
  exact ⟨h.1,Nat.add_le_add hn.2.le (h.2.trans_eq (programBody_eq b N p))⟩

def programOpening (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :=
  initFee n p b + (b+2+programBody b N p)

def programFeed (b M : ℕ) (N : Fin n → List (Fin n)) (w : Rows n p) :=
  sweepFeed b M (runProgram b N p) w

theorem programFeed_good (N : Fin n → List (Fin n)) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (hd : d < 2^stackWidth n p) (he : ∀ t ∈ eligible N p, (pairFormula N p t).size < d) :
    Radix.Joint.Good (fun m : PairStore n p b => m.size = d) (programFeed b M N w)
      (fun j => entry N w j.1 j.2) (programOpening b N p) (segmentPoint n p b M) q := by
  let : Fact q.val.Prime := ⟨q.property⟩
  exact sweepFeed_good N w hw q hq (runProgram b N p) d (b+2+programBody b N p)
    (fun x m hm => runProgram_spec hq N p x hd he (m := m) hm)

end DyadicRank.Sieve.Pinned

import MathProofs.DyadicRank.MomentTwinDimensions

/-! A single initialized pair of register files suffices for all
rectangles. The stack holds one collision formula at a time. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Finset Tape.Formula Tape.Ram Sieve.Pinned Cache.Slots
variable {n b q : ℕ}

def Plan.volume (P : Plan n) := P.jobs.card*(n+1)

def workRate (p b a L : ℕ) := coefficient (p+2)*stepRate b a L

def Plan.cap (P : Plan n) (p b : ℕ) :=
  P.volume * workRate p b (regWidth n (p+2)) (stackWidth n (p+2)) + 1

theorem Plan.part_fee (P : Plan n) (p b a L : ℕ) (t : Pair n) :
    partFee b a L (P.part p t).size + 1 ≤ (n+1)*workRate p b a L := by
  have h : transfer a b + L + 3 ≤ stepRate b a L := by
    rw [stepRate_eq]
    unfold transfer
    omega
  have hs : (P.part p t).size + 1 ≤ (n+1)*coefficient (p+2) := by
    have hf := (P.part_bound p t).2
    rw [coefficient,Nat.mul_add]
    omega
  have hc := Nat.mul_le_mul_right (stepRate b a L) hs
  rw [Nat.succ_mul,Nat.mul_assoc (n+1)] at hc
  unfold partFee workRate
  omega

theorem Plan.sum_fee (P : Plan n) (p b : ℕ) :
    sumFee b (regWidth n (p+2)) (stackWidth n (p+2)) (P.part p) P.jobs ≤ P.cap p b := by
  unfold sumFee Plan.cap
  refine Nat.succ_le_succ ((sum_le_sum (fun t (_ : t ∈ P.jobs) =>
    P.part_fee p b (regWidth n (p+2)) (stackWidth n (p+2)) t)).trans_eq ?_)
  rw [sum_const,Nat.nsmul_eq_mul,Plan.volume,Nat.mul_assoc]

def Plan.run (P : Plan n) (p q : ℕ) (x : Role p × Fin n → ℕ) (m : Bank n p b) :=
  series q (regWidth n (p+2)) (stackWidth n (p+2)) (P.part p) P.jobs.toList (beginRun x m)

theorem Plan.Sound.run_spec [Fact q.Prime] (hq : q ≤ 2^b)
    {P : Plan n} {N : Fin n → List (Fin n)} (h : P.Sound N) (p : ℕ)
    (x : Role p × Fin n → ZMod q) {m : Bank n p b} (hm : m.size = depthLimit n (p+2)) :
    let z := P.run p q (Tape.Words.regs x) m
    Ready (depthLimit n (p+2)) x ((circuit N p).all x).1 z.1 ∧ z.2 ≤ P.cap p b := by
  have hd (t : Pair n) : (P.part p t).size ≤ depthLimit n (p+2) :=
    (P.part_bound p t).2.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ 7))
  have hr := gather_spec hq (regWidth n (p+2)) (stackWidth n (p+2)) (addresses n (p+2)).2
    (P.part p) P.jobs (fun t _ => ⟨(P.part_bound p t).1,hd t⟩) x (m := m) hm
  rw [← h.all_eq x]
  exact ⟨hr.1,hr.2.trans (P.sum_fee p b)⟩

end DyadicRank.MomentTwin

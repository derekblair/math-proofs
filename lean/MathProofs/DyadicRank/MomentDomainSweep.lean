import MathProofs.DyadicRank.MomentDomainValue

/-! Reuse the full register address space and the old one-segment
depth. Only the sum of segment fees uses the smaller local sizes. -/
noncomputable section
namespace DyadicRank.MomentDomain
open Finset Tape.Formula Tape.Ram Sieve.Pinned Cache.Slots
open MomentTwin (Plan Pair Bank workRate)
open MomentTicket (jobs support)
open Route (Input)
variable {n b q : ℕ}

theorem dimensions (P : Plan n) (N : Input n) (p : ℕ) (t : Pair n) :
    (part P N p t).peak ≤ 3*(p+2) ∧
      (part P N p t).size ≤ ((support P N t).card+1)*factor (p+2) 2 := by
  let f := MomentTwin.rows (P.first p t) (P.last p t) (P.mid p t)
  have hp := peak_inject (support P N t) (p+2) 0 f (fun i a => (P.row_bound p t i a).1)
  rw [Nat.zero_add] at hp
  exact ⟨hp,size_inject (support P N t) (p+2) 2 f (fun i a => (P.row_bound p t i a).2)⟩

def cap (P : Plan n) (N : Input n) (p b : ℕ) :=
  MomentTicket.volume P N * workRate p b (regWidth n (p+2)) (stackWidth n (p+2)) + 1

theorem part_fee (P : Plan n) (N : Input n) (p b a L : ℕ) (t : Pair n) :
    partFee b a L (part P N p t).size + 1 ≤ ((support P N t).card+1)*workRate p b a L := by
  have h : transfer a b + L + 3 ≤ stepRate b a L := by
    rw [stepRate_eq]
    unfold transfer
    omega
  have hs : (part P N p t).size + 1 ≤ ((support P N t).card+1)*coefficient (p+2) := by
    have hf := (dimensions P N p t).2
    rw [coefficient,Nat.mul_add]
    omega
  have hc := Nat.mul_le_mul_right (stepRate b a L) hs
  rw [Nat.succ_mul,Nat.mul_assoc ((support P N t).card+1)] at hc
  unfold partFee workRate
  omega

theorem sum_fee (P : Plan n) (N : Input n) (p b : ℕ) :
    sumFee b (regWidth n (p+2)) (stackWidth n (p+2)) (part P N p) (jobs P N) ≤ cap P N p b := by
  unfold sumFee cap
  refine Nat.succ_le_succ ((sum_le_sum (fun t (_ : t ∈ (jobs P N)) =>
    part_fee P N p b (regWidth n (p+2)) (stackWidth n (p+2)) t)).trans_eq ?_)
  rw [MomentTicket.volume,Finset.sum_mul]

def sweep (P : Plan n) (N : Input n) (p q : ℕ) (x : Role p × Fin n → ℕ) (m : Bank n p b) :=
  series q (regWidth n (p+2)) (stackWidth n (p+2)) (part P N p) (jobs P N).toList (beginRun x m)

theorem sweep_spec [Fact q.Prime] (hq : q ≤ 2^b)
    {P : Plan n} {N : Fin n → List (Fin n)} (h : P.Sound N) {p : ℕ} (hp : 0 < p)
    (x : Role p × Fin n → ZMod q) {m : Bank n p b} (hm : m.size = depthLimit n (p+2)) :
    let z := sweep P N p q (Tape.Words.regs x) m
    Ready (depthLimit n (p+2)) x ((circuit N p).all x).1 z.1 ∧ z.2 ≤ cap P N p b := by
  have hd (t : Pair n) : (part P N p t).size ≤ depthLimit n (p+2) :=
    by
      have hc : (support P N t).card ≤ n := by
        simpa only [Fintype.card_fin] using card_le_univ (support P N t)
      exact (dimensions P N p t).2.trans
        (Nat.mul_le_mul (Nat.succ_le_succ hc) (Nat.le_add_right _ 7))
  have hr := gather_spec hq (regWidth n (p+2)) (stackWidth n (p+2)) (addresses n (p+2)).2
    (part P N p) (jobs P N) (fun t _ => ⟨(dimensions P N p t).1,hd t⟩) x (m := m) hm
  rw [← adjoints h hp x]
  exact ⟨hr.1,hr.2.trans (sum_fee P N p b)⟩

end DyadicRank.MomentDomain

import URMRadixIndex
import URMSearchCost
import URMValueCalls

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix
open URMChoice URMTreewidth
variable {b : ℕ} {R : Type} [CommRing R]

def trialBits (b : ℕ) := (Nat.log 2 (b+1)+4)*(21*b+2)

def workBits (b : ℕ) := attemptBits b + trialBits b + 4

theorem trials (b : ℕ) :
    cutLimit b ≤ 2^trialBits b ∧ keyLimit b ≤ 2^trialBits b ∧ states b ≤ 2^trialBits b := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b+1)
  have big : 7*b+2 ≤ 2^(Nat.log 2 (b+1)+4) := by
    rw [show Nat.log 2 (b+1)+4 = Nat.log 2 (b+1)+1+3 by omega,pow_add]
    omega
  have minor (a d : ℕ) (l : a ≤ 7*b+2) (r : d ≤ 21*b+2) : a^d ≤ 2^trialBits b := by
    rw [trialBits,pow_mul]
    exact (Nat.pow_le_pow_left (l.trans big) d).trans
      (Nat.pow_le_pow_right (by positivity) r)
  refine ⟨?_,minor (4*b+2) (21*b) (by omega) (by omega),
    minor (4*b+2) (15*b+2) (by omega) (by omega)⟩
  have top := minor (7*b+2) (7*b+1+1) le_rfl (by omega)
  rw [pow_succ'] at top
  exact (Nat.mul_le_mul (show 7*b+1 ≤ 7*b+2 by omega)
    (Nat.pow_le_pow_left (show 2 ≤ 7*b+2 by omega) (7*b+1))).trans top

/-- One setup, a loop allowance for both child tables, actual attempts,
searches and value calls. Charge the full function domain of the key
search in addition to the permutation tests. Even a complete root
lookup is budgeted at every node. Units are local operations. -/
def work (X : R) (t : Tree b) :=
  1 + states b * states b + localVisits X t + searchTrials X t +
    (incoming (compile X t)).length * keyLimit b + valueCost X 1 1 t +
    (table (compile X t)).length

theorem work_bound (X : R) (t : Tree b) : work X t ≤ 2^workBits b := by
  obtain ⟨cut,keyCap,state⟩ := trials b
  let N := 2^(attemptBits b + trialBits b)
  have factor : N = 2^attemptBits b * 2^trialBits b := pow_add _ _ _
  have pos : 1 ≤ N := by unfold N; positivity
  have cap : attempts b ≤ N := (attempts_power b).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have sq : states b * states b ≤ attempts b := by
    rw [attempts,← mul_assoc]
    exact le_mul_of_one_le_right (Nat.zero_le _) (le_trans (by decide) (two_branches b))
  have cand : localVisits X t ≤ N := (localVisits_le X t).trans cap
  have keys : (incoming (compile X t)).length * keyLimit b ≤ N := by
    rw [factor]
    exact Nat.mul_le_mul ((incoming_length X t).trans (attempts_power b)) keyCap
  have tab : (table (compile X t)).length ≤ N :=
    (table_length X t).trans (state.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
  have totalTests : searchTrials X t ≤ N + N + N := by
    refine (search_bound X t).trans ?_
    rw [searchLimit,mul_add,mul_add,factor]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (attempts_power b) cut)
      (Nat.mul_le_mul (attempts_power b) keyCap)) (Nat.mul_le_mul (attempts_power b) state)
  have values := value_bound X 1 1 t
  have expand : 2^workBits b = N * 16 := by rw [workBits,pow_add] <;> rfl
  rw [work,expand]
  omega

theorem scheduled {V : Type} [DecidableEq V] (X : R) (a : Input V) (t : ℕ) (td : NiceTD V) :
    total (work X) (instructions a t td) ≤ td.nodeCount * 2^workBits (t+1) := by
  simpa only [instructions,schedule_nodes] using
    total_bound _ _ (work_bound X) (instructions a t td)

/-- The same bound holds for adaptive mask calls. No relationship
between the masks in the list is needed. -/
theorem batch {V : Type} [LinearOrder V] [Fintype V] (t : ℕ) (td : NiceTD V)
    (xs : List (Input V)) :
    let X := (base td.introEdges.card : Word td.introEdges.card)
    (xs.map fun a => total (work X) (instructions a t td)).sum ≤
      xs.length * (td.nodeCount * 2^workBits (t+1)) := by
  intro X
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (scheduled X a t td)

end URMForestLift.Reduction.Summary.Bits.Program.Radix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.trials
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.work_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.scheduled
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.batch

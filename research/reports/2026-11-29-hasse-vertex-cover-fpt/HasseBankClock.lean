import HasseBankReady

/-! Charge all recursive children to a parameter-dependent branching factor.
Only the cost of finishing an already populated bank enters the base budget. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def frameCharge (M S w B r n : ℕ) :=
  descentCost w B r + 4*w+8 + bankTime M S w B r n

/-- Width, child cost and local continuation cost occur affinely, even
though the raw offset enumeration can be exponential in the dimension. -/
theorem frameCharge_scale (M S r T : ℕ) (ht : 1 ≤ T) :
    frameCharge M S T T r T ≤ frameCharge M S 1 1 r 1 * T := by
  let a := frameCharge M S 0 0 r 0
  have eq : frameCharge M S T T r T + a*T = frameCharge M S 1 1 r 1 * T + a := by
    unfold a frameCharge bankTime traversalCost offsetCharge callTime shiftCost
      blockTime slotCharge descentCost
    ring
  have h := Nat.le_mul_of_pos_right a ht
  omega

theorem frameCharge_le {M S w B r n M' S' r' T : ℕ} (hm : M ≤ M') (hs : S ≤ S')
    (hw : w ≤ T) (hb : B ≤ T) (hr : r ≤ r') (hn : n ≤ T) :
    frameCharge M S w B r n ≤ frameCharge M' S' T T r' T := by
  unfold frameCharge bankTime traversalCost offsetCharge offsetScanCost digitCost testCost
    callTime shiftCost blockTime slotCharge issueCost descentCost
  gcongr <;> omega

def branchFactor (h : ℕ) :=
  frameCharge (4*h+2) (4*h+2 + types (2*h)) 1 1 (types (2*h)) 1 + 1

theorem branchFactor_prim : Nat.Primrec branchFactor := by
  unfold branchFactor frameCharge bankTime traversalCost offsetCharge offsetScanCost
    digitCost testCost callTime shiftCost blockTime slotCharge issueCost descentCost types
  with_reducible repeat' first
    | exact Nat.Primrec.const _
    | apply HasseCounting.plus
    | apply HasseCounting.times
    | apply HasseCounting.power
  all_goals exact Nat.Primrec.id

theorem branchFactor_mono : Monotone branchFactor := by
  intro x y h
  unfold branchFactor
  apply Nat.add_le_add_right
  refine frameCharge_le (T := 1) ?_ ?_ le_rfl le_rfl ?_ le_rfl
  · omega
  · unfold types; gcongr
  · unfold types; gcongr

def bankClock (h base r : ℕ) := (branchFactor h)^r * base

theorem bankClock_mono (h base : ℕ) : Monotone (bankClock h base) :=
  fun _ _ le => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) le)

theorem bankClock_step {M S w h base r n : ℕ} (hm : M ≤ 4*h+2)
    (hs : S ≤ 4*h+2 + types (2*h)) (hr : r ≤ types (2*h))
    (hw : w ≤ base) (hn : n ≤ base) (hb : 1 ≤ base) :
    frameCharge M S w (bankClock h base r) r n ≤ bankClock h base (r+1) := by
  have le : base ≤ bankClock h base r := by
    simpa [bankClock] using bankClock_mono h base (Nat.zero_le r)
  refine (frameCharge_le hm hs (hw.trans le) le_rfl hr (hn.trans le)).trans ?_
  refine (frameCharge_scale _ _ _ _ (hb.trans le)).trans ?_
  unfold bankClock
  rw [pow_succ',Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- An absolute exponent for a local flow also suffices for all descents
after raising it to at least the exponent for computing the sample width. -/
structure LocalBudget where
  time : Input → ℕ
  factor : ℕ → ℕ
  degree : ℕ
  prim : Nat.Primrec factor
  bound : ∀ I k, hasCoverAtMost I k →
    time I ≤ factor k * ((encodeInput I).length+1)^degree

namespace LocalBudget

noncomputable def base (b : LocalBudget) (I : Input) := width I + b.time I + 1

noncomputable def recursiveTime (b : LocalBudget) (I : Input) :=
  bankClock (Exec.core I).length (b.base I) (types (Exec.core I).length) + 3

def recursiveFactor (b : LocalBudget) (k : ℕ) :=
  (branchFactor (2*k))^(types (2*k)) * (8 * Reader.scale (2*k)^3 + b.factor k + 1) + 3

theorem recursiveFactor_prim (b : LocalBudget) : Nat.Primrec b.recursiveFactor := by
  have h := HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id
  have a := plus h (Nat.Primrec.const 1)
  exact plus (HasseCounting.times (power (branchFactor_prim.comp h)
    (plus h (HasseCounting.times a a)))
    (plus (plus Reader.width_primitive b.prim) (Nat.Primrec.const 1))) (Nat.Primrec.const 3)

theorem recursive_bound (b : LocalBudget) (I : Input) (k : ℕ) (hk : hasCoverAtMost I k) :
    b.recursiveTime I ≤ b.recursiveFactor k * ((encodeInput I).length+1)^(max 3 b.degree) := by
  let h := (Exec.core I).length
  let L := (encodeInput I).length+1
  let d := max 3 b.degree
  have hh : h ≤ 2*k := by
    rw [show h = _ from (Exec.core_perm I).length_eq,Finset.length_toList]
    exact chosen_le hk
  have hl : 1 ≤ L := Nat.succ_pos _
  have one : 1 ≤ L^d := Nat.succ_le_of_lt (pow_pos hl _)
  have upper : b.base I ≤ (8 * Reader.scale (2*k)^3 + b.factor k + 1) * L^d := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add
      (raise (Reader.width_bound I hk) hl (le_max_left _ _))
      (raise (b.bound I k hk) hl (le_max_right _ _))) one
  have exp : branchFactor h ^ types h ≤ branchFactor (2*k) ^ types (2*k) :=
    (Nat.pow_le_pow_left (branchFactor_mono hh) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by unfold types; gcongr))
  rw [recursiveFactor,Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul exp upper) (Nat.le_mul_of_pos_right 3 one)

end LocalBudget
end HasseCounting.Stack.SampleSweep

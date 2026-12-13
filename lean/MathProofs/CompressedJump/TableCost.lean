import MathProofs.CompressedJump.TableJobs

/-! # Cubic preprocessing for the two finite dependency tables -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

theorem tabulate_bound [DecidableEq α] (xs : List α) (d : α → Nat) (init : β)
    (f : α → (α → β) → β) (key row : Plan) {h : Nat} (fits : xs.length ≤ 2^h) :
    (tabulate xs d init f key row).work ≤
      13 + xs.length*(31+cost row) + xs.length*(h*(65+2*cost key)) := by
  have m := sort_cost (key ▷ key ▷ block [test]) (fun a b => decide (d b ≤ d a)) xs fits
  simp only [cost,List.length_cons,List.length_nil] at m
  have e : 64+(cost key+(cost key+(0+1))) = 65+2*cost key := by omega
  rw [e] at m
  simp only [Job.work,tabulate,sort,cost,lengthOf,copyList,pass_cost,cons,
    List.length_cons,List.length_nil,(List.mergeSort_perm ..).length_eq]
  simp only [Nat.mul_add] at m ⊢
  omega

theorem row_cost (q : Nat) : cost (pairRow q) = 54 + 168*q := by
  simp only [pairRow,indexScan,privateMax,byDepth,depthRead,privateTest,candidate,
    makeLabel,labelOrder,tournament,select,relation,cons,pass_cost,cost,
    List.length_cons,List.length_nil]
  omega

def cube (q : Nat) := (q+1)*(q+1)*(q+1)
def rate (q : Nat) := (q+1)*logSteps q

theorem cube_expand (q : Nat) : cube q = q*q*q + 3*(q*q) + 3*q + 1 := by
  unfold cube;grind

theorem log_bounds (q : Nat) : q ≤ 2^logSteps q ∧ logSteps q ≤ q+1 :=
  ⟨Nat.lt_log2_self.le,Nat.succ_le_succ (Nat.log2_le_self _)⟩

variable [PartialOrder α] [DecidableEq α] [DecidableLT α] (types : List α) (L : α → Nat)

theorem offsets_cost : (offsets types L).work ≤ 128*cube types.length := by
  let q := types.length
  have h := tabulate_bound types (aboveCount types) 0
    (fun a t => upperMax (fun b => if a < b then t b + L b else 0) types)
    (countAbove q) (heightRow q) (log_bounds q).1
  refine h.trans ?_
  have c : cost (countAbove q) = 4+17*q := by
    simp only [countAbove,select,lengthOf,relation,cons,pass_cost,cost,List.length_cons,List.length_nil]
    omega
  have r : cost (heightRow q) = 2+14*q := by
    simp only [heightRow,relation,pass_cost,cost,List.length_cons,List.length_nil];omega
  rw [c,r,cube_expand]
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (log_bounds q).2)) _)
  have eq : 13+q*(31+(2+14*q))+q*((q+1)*(65+2*(4+17*q))) =
      13+106*q+121*(q*q)+34*(q*q*q) := by grind
  change 13+q*(31+(2+14*q))+q*((q+1)*(65+2*(4+17*q))) ≤ 128*(q*q*q+3*(q*q)+3*q+1)
  rw [eq];omega

attribute [local instance] Scheduler.labelLT

theorem priorities_cost (h : α → Nat) :
    (priorities types L h).work ≤ 512*cube types.length := by
  let q := types.length
  have fits : (pairs types).length ≤ 2^(logSteps q + logSteps q) := by
    rw [pair_count,Nat.pow_add];exact Nat.mul_le_mul (log_bounds q).1 (log_bounds q).1
  have b := tabulate_bound (pairs types) (meetAt h) false (row types L h)
    pairLevel (pairRow q) fits
  rw [row_cost,show cost pairLevel = 6 from rfl,pair_count] at b
  have m : cost (makePairs q) = 2 + q*(9+19*q) := by
    simp only [makePairs,copyList,cons,pass_cost,cost,List.length_cons,List.length_nil];grind
  refine (Nat.add_le_add m.le b).trans ?_
  have le := Nat.add_le_add (log_bounds q).2 (log_bounds q).2
  apply Nat.le_trans (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)) _) _)
  have eq : 2+q*(9+19*q)+(13+q*q*(31+(54+168*q))+q*q*((q+1+(q+1))*(65+2*6))) =
      15+9*q+258*(q*q)+322*(q*q*q) := by grind
  rw [cube_expand]
  dsimp only [q] at eq ⊢
  rw [eq];omega

theorem tables_cost : (tables types L).work ≤ 700*cube types.length := by
  have a := offsets_cost types L
  have b := priorities_cost types L (offsets types L).val
  unfold Job.work at a b ⊢
  simp only [tables,lengthOf,cost,cons,pass_cost,List.length_cons,List.length_nil]
  rw [cube_expand] at a b ⊢
  omega

end CompressedJump.Scheduler.Fast.RAM

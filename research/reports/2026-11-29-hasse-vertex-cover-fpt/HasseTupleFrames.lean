import HasseBankSweep

/-! Stack the current tuple before giving the odometer to a child. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Odometer CoMoMRecursiveEvaluator CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def park : Flow Reg := moveWord (work 3) (work 19) (work 12)

def recallTuple : Flow Reg :=
  .seq (times (work 11) (work 12) (transferRun (work 19) (work 13) (work 14)))
    (times (work 11) (work 12) (transferRun (work 13) (work 3) (work 14)))

def parked (s : Store Reg) (xs : List ℕ) :=
  s[work 19 ↦ ulist xs ++ s (work 19)]

theorem park_runs {M r : ℕ} {s : Store Reg} (h : SweepReady M r s) (xs : List ℕ) :
    Runs park (visiting s xs) (parked s xs) (2*(xs.sum+xs.length)+2) := by
  have a := moveWord_runs (A := work 3) (B := work 19) (T := work 12)
    (by decide) (ulist xs) (s := visiting s xs) rfl (h.scratch 12 (by decide) (by decide))
  refine a.congr ?_ (by rw [length_ulist])
  simp [visiting,parked,← h.empty]

theorem recall_exact {M r : ℕ} {s : Store Reg} (h : SweepReady M r s) (xs : List ℕ)
    (hx : xs.length = r) :
    Runs recallTuple (parked s xs) (visiting s xs) (2*seekTicks xs r) := by
  let v := parked s xs
  let hist := s (work 19)
  have a := seek_exact (C := work 19) (C' := work 13) (I := work 11) (I' := work 12)
    (T := work 14) (by decide) xs r hx.ge hist List.nil (s := v) rfl
    (h.scratch 13 (by decide) (by decide))
    (h.scratch 14 (by decide) (by decide))
  rw [List.drop_of_length_le hx.le,List.take_of_length_le hx.le,ulist_nil,
    List.nil_append,List.append_nil] at a
  have hr : xs.reverse.length = r := by simp [hx]
  let u := s[work 13 ↦ ulist xs.reverse]
  have b := seek_exact (C := work 13) (C' := work 3) (I := work 11) (I' := work 12)
    (T := work 14) (by decide) xs.reverse r hr.ge List.nil List.nil (s := u)
    (by rw [List.append_nil]; rfl) h.empty
    (h.scratch 14 (by decide) (by decide))
  rw [List.drop_of_length_le hr.le,List.take_of_length_le hr.le,List.reverse_reverse,
    ulist_nil,List.append_nil,List.append_nil] at b
  have h12 := h.scratch 12 (by decide) (by decide)
  have h13 := h.scratch 13 (by decide) (by decide)
  have clean (q : Store Reg) (hc : q (work 11) = unary r) (he : q (work 12) = []) :
      q[work 11 ↦ unary r][work 12 ↦ []] = q := by
    rw [← hc,Function.update_eq_self,← he,Function.update_eq_self]
  rw [clean v h.count h12] at a
  rw [clean u h.count h12] at b
  have eq : v[work 19 ↦ hist][work 13 ↦ ulist xs.reverse] = u := by
    simp [v,parked,hist,u]
  rw [eq,clean u h.count h12] at a
  rw [clean (u[work 13 ↦ []][work 3 ↦ ulist xs]) h.count h12] at b
  have same : seekTicks xs.reverse r = seekTicks xs r := by
    unfold seekTicks
    rw [List.take_of_length_le hr.le,List.take_of_length_le hx.le,List.sum_reverse]
  rw [same] at b
  refine (a.seq b).congr ?_ (by rw [two_mul])
  simp [u,visiting,← h13]

theorem recall_runs {M r : ℕ} {s : Store Reg} (h : SweepReady M r s) (xs : List ℕ)
    (hx : xs.length = r) :
    RunsLE recallTuple (parked s xs) (visiting s xs) (2*(r*(2*xs.sum+4)+r+2)) := by
  exact (recall_exact h xs hx).le (Nat.mul_le_mul_left 2 (seekTicks_le xs r))

end HasseCounting.Stack.SampleSweep

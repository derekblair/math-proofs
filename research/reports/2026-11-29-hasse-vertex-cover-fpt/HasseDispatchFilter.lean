import HasseDispatchPlacement

/-! The empty input still traverses every grid point. Each point runs
the same four masks. Only the empty selection reaches the determinant
tests, and both augmented matrices are the one-by-one matrix [1]. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem range_eq (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, ih]

section Prices
open Odometer Minor

private theorem determinant (P : ℕ → ℕ → ℤ) (k : ℕ) :
    (Matrix.of fun i j : Fin 1 => augSub P [] [] k i j).det = 1 := by
  rw [Matrix.det_fin_one]
  rfl

private theorem passed (P : ℕ → ℕ → ℤ) : minorsBad 52 P 0 2 = 0 := by
  rw [minorsBad, range_eq]
  change [0, 0, 0, 0 + [augBad 52 P [] [] 0, augBad 52 P [] [] 1].sum].sum = 0
  have a (k : ℕ) : augBad 52 P [] [] k = 0 := by
    change bad 52 (Matrix.of fun i j : Fin 1 => augSub P [] [] k i j).det = 0
    rw [determinant]
    rfl
  rw [a, a]
  rfl

private theorem costs (P : ℕ → ℕ → ℤ) : minorsTicks 2 0 52 P = 15450 := by
  have det : Det.detTicks 1 52 = 7270 := by
    have sweep : orderSweepTicks 1 1 Det.never (fun _ _ => 1) (Det.termTicks 1 52) =
        (16 + (Det.termTicks 1 52 [0] + 2)) + 10 + 1 + 1 := by
      rw [orderSweepTicks, sweepTicks, pow_one, Finset.sum_range_one]
      rfl
    rw [Det.detTicks, sweep, Det.termTicks, Det.productTicks, Finset.sum_range_one]
    rfl
  have aug (k : ℕ) : augTicks 2 52 P [] [] k = 7561 + 5*k := by
    have build : buildTicks 52 [] [k] = 2 := by simp [buildTicks, scanTicks]
    change 1 + (2*k+3) + (3*(52+1)+4 + (0*(3*(52+1)+5) + 1 + (0+1))) +
      buildTicks 52 [] [k] + 2 + 1 + checkTicks 1 52 (Det.detTicks 1 52)
        (Matrix.of fun i j : Fin 1 => augSub P [] [] k i j).det + (k+1) + (2*k+3) = _
    have check : checkTicks 1 52 7270 1 = 7383 := by decide +kernel
    rw [build, det, determinant, check]
    omega
  have tests : testsTicks 2 0 52 P [0,0] = 15142 := by
    change 1 + scanTicks (augTicks 2 52 P [] []) [1,0] = _
    rw [scanTicks, range_eq]
    change 1 + (([augTicks 2 52 P [] [] 1 + 1, augTicks 2 52 P [] [] 0 + 1].sum + 1) + 11) = _
    rw [aug, aug]
    rfl
  let price := roundTicks 2 0 52 P
  have first : price [1,1] = 63 := by
    simp only [price, roundTicks, roundCharge, splitTicks, range_eq]
    rfl
  have second : price [0,1] = 57 := by
    simp only [price, roundTicks, roundCharge, splitTicks, range_eq]
    rfl
  have third : price [1,0] = 57 := by
    simp only [price, roundTicks, roundCharge, splitTicks, range_eq]
    rfl
  have last : price [0,0] = 15193 := by
    simp only [price, roundTicks, roundCharge, splitTicks, range_eq, tests]
    rfl
  change 28 + sweepTicks 2 2 price + 5 + 2 + 3 = _
  rw [sweepTicks, range_eq]
  change 28 + ([price [1,1]+3+1, price [0,1]+11+1, price [1,0]+3+1,
    price [0,0]+20+1].sum + 1) + 5 + 2 + 3 = _
  rw [first, second, third, last]
  rfl

end Prices

private theorem same_clock {p : Flow Bus} {s t u : Store Bus} {n m : ℕ}
    (a : Runs p s t n) (b : Runs p s u m) : n = m := by
  have place : Placed (Replay.standalone p) p some none := fun _ => rfl
  have stop (v : Store Bus) : Trace (Replay.standalone p) (some none) v none v 1 :=
    .step rfl .refl
  exact Nat.add_left_cancel
    (((a.trace place).append (stop t)).halt_length ((b.trace place).append (stop u)))

private theorem visit {g : Grid.Reg → Bus} (inj : Function.Injective g)
    {P : ℕ → ℕ → ℤ} {m : ℕ} (h : Grid.MinorVisit g 2 0 52 P m) : m = 15450 := by
  obtain ⟨_, s, _, run, _, mz, cn, wid, tab, clear⟩ := h
  let r := fun x => g (.minor x)
  have hr : Function.Injective r := fun _ _ e => Grid.Reg.minor.inj (inj e)
  have fr : Minor.Frame r 2 0 52 (Minor.pTable 2 0 52 P) s :=
    ⟨mz, cn, wid, tab, fun x hx => clear x (fun a => hx (List.mem_append_left _ a))⟩
  have exactRun := Minor.minors_exact hr fr (fun x hx => by
    refine clear x ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> decide)
  exact (same_clock run exactRun).trans (costs P)

private theorem filter_run {g : Grid.Reg → Bus} (inj : Function.Injective g)
    {D B : ℕ → ℕ → ℤ} {s : Store Bus} (hs : Grid.Start g 2 0 52 49 D B s) :
    Runs (Grid.filter g) s
      (Function.update s (g .Mask) (Reader.bits (fun _ => true) 49 ++ s (g .Mask))) 757399 := by
  obtain ⟨m, visits, run⟩ := Grid.filter_exact inj hs
  refine run.congr ?_ ?_
  · have mask : Grid.maskBits 52 D B 0 2 49 = Reader.bits (fun _ => true) 49 := by
      simp [Grid.maskBits, passed, Reader.bits]
    rw [mask]
  · have same (j : ℕ) (hj : j < 49) :
        (m j, Minor.minorsBad 52 (Grid.pt D B (j+1)) 0 2) = (15450,0) :=
      Prod.ext (visit inj (visits j hj)) (passed _)
    rw [Grid.filterTicks_congr (b := fun _ => (15450,0)) same]
    simp only [Grid.filterTicks, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rfl

/-- From the two-bit accumulator and one-counter census, run the actual
size, table and filter programs. The 49 mask bits are all set. -/
theorem grid_run :
    Runs (Layout.gridOf layout) seed (wire.embed seed (gridFile [0])) 758147 := by
  have hi : Layout.Input layout 0 0 seed := by
    refine ⟨rfl, rfl, ?_⟩
    intro x _
    unfold layout
    split_ifs <;> rfl
  have hg : Function.Injective (fun x => layout (.grid x)) :=
    fun _ _ e => Layout.Reg.grid.inj (mount.inj e)
  have sized := Layout.sizes_exact mount.inj hi
  have ready := Layout.start_of_sizes mount.inj hi
  have tab := Layout.tables_exact mount.inj ready
  have filt := filter_run hg (Layout.grid_start mount.inj ready)
  refine (sized.seq (tab.seq filt)).congr ?_ ?_
  · funext x
    cases x with
    | work v =>
      cases v with
      | reg u => cases u <;> rfl
      | _ => rfl
    | _ => rfl
  · have sizes : Layout.sizesTicks 0 0 = 715 := by
      simp only [Layout.sizesTicks, Layout.pointSizeTicks, Layout.pow2Ticks, range_eq]
      rfl
    have tables : Layout.tablesTicks (Layout.width 0 0) 0 = 33 := by
      simp only [Layout.tablesTicks, Layout.buildTicks, Layout.visitTicks, Nat.zero_mul,
        Finset.range_zero, Finset.sum_empty]
      rfl
    rw [sizes, tables]

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep

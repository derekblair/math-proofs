import HasseProbeActions
import HasseProbeDispatch

/-! The two probes left in sample 1. The old count already checks
all endpoints. Alignment and strict acceptance at the single dispatch
supply the word checks for both intervals and the required clock bound. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {xs : Issued.Ranges} {stop prior : ℕ} {I : Input}

private theorem sweep_bounds {lo hi total : ℕ}
    (ok : Issued.sweep stop xs lo hi total = some prior) :
    ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop := by
  induction xs generalizing lo hi total with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [Issued.sweep] at ok
    split at ok
    · rename_i valid
      intro r hr
      rcases List.mem_cons.mp hr with rfl | tail
      · exact valid.2
      · exact ih ok r tail
    · contradiction

theorem count_bounds (ok : Issued.count stop xs = some prior) :
    ∀ r ∈ xs, r.1 ≤ r.2 ∧ r.2 ≤ stop := by
  unfold Issued.count at ok
  exact fun r h => sweep_bounds ok r (List.mem_mergeSort.mpr h)

theorem reached {p : ℕ} (bound : p < 196) (run : Dispatched I (p/4)) :
    Probes.hi p ≤ pairedTicks I := by
  obtain ⟨s,u,valid,clock,pass⟩ := run
  have check := UnitPackets.probes p bound valid clock pass 0 0
  have pos := (Probes.address p bound).2.2.2.2.1
  have code := (Tandem.check_interval I 0 0 _ _ _).mp check (Probes.hi p-1) (by omega) (by omega)
  have lt := (List.getElem?_eq_some_iff.mp code).1
  rw [(capture_all I).2] at lt
  omega

/-- Apply at either stop. No acceptance test for a whole complement
or separate reachability assumption at the global stop is used. -/
theorem second_sample (run : Dispatched I 1) (old : Issued.count stop xs = some prior)
    (six : (Probes.lo 6,Probes.hi 6) ∈ Issued.gaps stop xs)
    (seven : (Probes.lo 7,Probes.hi 7) ∈ Issued.gaps stop xs) :
    let next := xs ++ schedule [6,7]
    Issued.count stop next = some (prior + 3727551103157659) ∧
    (Issued.gaps stop next).length + 2 = (Issued.gaps stop xs).length ∧
    Issued.gaps stop next =
      (Issued.gaps stop xs).filter (fun r => !Issued.selectedGap (ranges [6,7]) r) ∧
    (∀ a b want, Tandem.credited I a b stop (extend [6,7] want) next =
      some (prior + 3727551103157659) ↔ Tandem.credited I a b stop want xs = some prior) ∧
    ∀ i, Issued.Contains (schedule [6,7]) i → ∀ d,
      ∃ x, inspectAt I d i = some x ∧ CompiledAt I i x ∧
        x.code = 793 ∧ x.result.2.2.map Prod.snd = [1,1,3,3] := by
  have fits := reached (p := 7) (by decide) run
  let cuts := [(Probes.lo 6,Probes.hi 6),(Probes.lo 7,Probes.hi 7)]
  have order : Issued.Spaced 0 (Probes.hi 7) cuts := by
    simp only [cuts,Issued.Spaced]
    decide +kernel
  have runs : (4 : ℕ) < 6 → ∀ k : ℕ, 4/3 ≤ k → 3*k < 6 → Dispatched I k := by
    intro _ k low high
    rwa [show k = 1 by omega]
  have holes : ∀ p ∈ segment 4 6, (Probes.lo p,Probes.hi p) ∈ cuts := by
    rw [restart.1]
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> simp [cuts]
  obtain ⟨u,rows,kept,_,_,_,eq,pass⟩ :=
    from_dispatch (m := 4) (n := 6) 0 0 fits order (by decide) (by decide) runs holes
  have sub : ∀ r ∈ cuts, r ∈ Issued.gaps stop xs := by
    intro r hr
    simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact six
    · exact seven
  have result := resume eq fits order pass (by decide) old (count_bounds old) sub
    6 (by decide) (by decide)
  dsimp only at result
  rw [restart.2.2.1,restart.1] at result
  refine ⟨result.1,result.2.1,result.2.2.1,result.2.2.2,?_⟩
  intro i hit d
  rw [← restart.1] at hit
  exact (compiled (k := 6) eq fits order pass (by decide) (by decide) (by decide) hit d).2

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch

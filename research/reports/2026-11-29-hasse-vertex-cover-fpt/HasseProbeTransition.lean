import HasseProbeCutoff
import HasseProbeProgression

/-! Simultaneous accounting and action statements for every prefix of
a batch. The old interval count need not be a successful word test. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch
open HasseVertexCoverFPT (Input)
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def Transition (I : Input) (stop prior : ℕ) (xs : Issued.Ranges) (m k : ℕ) : Prop :=
  let ps := segment m k
  let next := xs ++ schedule ps
  let total := prior + (price k-price m)
  Issued.count stop next = some total ∧
  (Issued.gaps stop next).length + (k-m) = (Issued.gaps stop xs).length ∧
  Issued.gaps stop next =
    (Issued.gaps stop xs).filter (fun r => !Issued.selectedGap (ranges ps) r) ∧
  (∀ a b want, Tandem.credited I a b stop (extend ps want) next = some total ↔
    Tandem.credited I a b stop want xs = some prior) ∧
  ∀ i, Issued.Contains (schedule ps) i → ∀ d,
    (∃! q : ℕ × Lane, q.1 ∈ ps ∧ q.1 < 196 ∧ Probes.Reads q.1 i q.2) ∧
    ∃ x, inspectAt I d i = some x ∧ CompiledAt I i x ∧
      x.code = 793 ∧ x.result.2.2.map Prod.snd = [1,1,3,3]

variable {I : Input} {xs : Issued.Ranges} {stop prior m n : ℕ}

theorem of_selection {rows kept : List GapPackets.Receipt}
    (last : n ≤ 147) (old : Issued.count stop xs = some prior)
    (holes : ∀ p ∈ segment m n, (Probes.lo p,Probes.hi p) ∈ Issued.gaps stop xs)
    (fits : cutoff (segment m n) ≤ pairedTicks I)
    (order : Issued.Spaced 0 (cutoff (segment m n)) (ranges (segment m n)))
    (eq : rows.map GapPackets.decode = (ranges (segment m n)).map (GapPackets.reference I))
    (pass : GapPackets.removeOrdered 793 rows (ranges (segment m n)) = some kept) :
    ∀ k, m ≤ k → k ≤ n → Transition I stop prior xs m k := by
  have sub : ∀ r ∈ ranges (segment m n), r ∈ Issued.gaps stop xs := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact holes p hp
  intro k lo hi
  have result := resume eq fits order pass last old (count_bounds old) sub k lo hi
  dsimp only at result
  rw [price_segment lo (hi.trans last)] at result
  exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2,
    fun _ hit d => compiled eq fits order pass lo hi last hit d⟩

theorem transitions (le : m ≤ n) (last : n ≤ 147)
    (runs : m < n → ∀ k, m/3 ≤ k → 3*k < n → Dispatched I k)
    (old : Issued.count stop xs = some prior)
    (holes : ∀ p ∈ segment m n, (Probes.lo p,Probes.hi p) ∈ Issued.gaps stop xs) :
    ∀ k, m ≤ k → k ≤ n → Transition I stop prior xs m k := by
  obtain ⟨fits,order⟩ := batch_order le last runs
  obtain ⟨u,rows,kept,_,_,_,eq,pass⟩ :=
    from_dispatch 0 0 fits order le last runs (fun p hp => List.mem_map.mpr ⟨p,hp,rfl⟩)
  exact of_selection last old holes fits order eq pass

/-- A single dispatch suffices even when starting or stopping
inside a sample. This includes an empty selection at either end. -/
theorem one_sample {s : ℕ} (bound : s < 49) (run : Dispatched I s)
    (first : 3*s ≤ m) (le : m ≤ n) (last : n ≤ 3*s+3)
    (old : Issued.count stop xs = some prior)
    (holes : ∀ p ∈ segment m n, (Probes.lo p,Probes.hi p) ∈ Issued.gaps stop xs) :
    ∀ k, m ≤ k → k ≤ n → Transition I stop prior xs m k := by
  refine transitions le (by omega) ?_ old holes
  intro _ j low high
  rwa [show j = s by omega]

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.ProbeBatch

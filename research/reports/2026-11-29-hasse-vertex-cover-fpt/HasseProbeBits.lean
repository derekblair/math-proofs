import HasseProbeCuts
import HasseDivisionLanes

/-! Invert an absolute clock to a slice, page, vector and bit.
The page component counts reuses of the same storage. A bit in
the unused high part of a last vector is never returned. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Probes
open HasseVertexCoverFPT
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private def containsBit (p i j : ℕ) := decide (boundary p j ≤ i ∧ i < boundary p (j+1))

def locate (p i : ℕ) : Option Lane :=
  ((List.range (parts p)).find? (containsBit p i)).map fun s =>
    let j := i-boundary p s
    (s,j/8192,j%8192/256,j%256)

def Reads (p i : ℕ) (x : Lane) : Prop :=
  x.1 < parts p ∧ x.2.2.1 < 32 ∧ x.2.2.2 < 256 ∧
    i = boundary p x.1 + DivisionGaps.offset x ∧ i < boundary p (x.1+1)

theorem locate_none (p i : ℕ) (lt : p < 196) :
    locate p i = none ↔ ¬ (lo p ≤ i ∧ i < hi p) := by
  rw [locate,Option.map_eq_none_iff,List.find?_eq_none,← covers p i lt]
  constructor
  · rintro absent ⟨r,mem,hit⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    exact absent s hs (decide_eq_true hit)
  · intro miss s hs hit
    exact miss ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,of_decide_eq_true hit⟩

theorem locate_some (p i : ℕ) (lt : p < 196) (x : Lane) :
    locate p i = some x ↔ Reads p i x := by
  constructor
  · rw [locate,Option.map_eq_some_iff]
    rintro ⟨s,found,rfl⟩
    have bound := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have span : boundary p s ≤ i ∧ i < boundary p (s+1) := by
      simpa only [containsBit,decide_eq_true_eq] using List.find?_some found
    refine ⟨bound,?_,?_,?_,span.2⟩ <;> dsimp only [DivisionGaps.offset] <;> omega
  · rintro hit
    obtain ⟨s,page,vec,bit⟩ := x
    have low : boundary p s ≤ i := by rw [hit.2.2.2.1]; exact Nat.le_add_right _ _
    have mem : Replay.Batch.Issued.Contains (slices p) i :=
      ⟨_,List.mem_map.mpr ⟨s,List.mem_range.mpr hit.1,rfl⟩,low,hit.2.2.2.2⟩
    have present : locate p i ≠ none := fun h =>
      (locate_none p i lt).mp h ((covers p i lt).mp mem)
    unfold locate at present ⊢
    cases found : (List.range (parts p)).find? (containsBit p i) with
    | none => simp [found] at present
    | some t =>
      have span : boundary p t ≤ i ∧ i < boundary p (t+1) := by
        simpa only [containsBit,decide_eq_true_eq] using List.find?_some found
      have same : t = s := Tandem.adjacent_unique (monotone p) span ⟨low,hit.2.2.2.2⟩
      subst t
      rw [Option.map_some,Option.some.injEq]
      dsimp only [Reads,DivisionGaps.offset] at hit
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega

/-- Associate the returned bit pair with the actual compiled edge
and its ordered reads and writes, conditional on a live band check. -/
theorem actions {I : Input} {keep : ℕ → Bool} {r : Recorder I keep} {a : Passage r}
    {p i fuel : ℕ} {lane : Lane} (lt : p < 196)
    (ok : Interior.readGap r (lo p) (hi p) fuel = some a)
    (runs : Interior.encode a.parts = [(793,hi p-lo p)])
    (hit : locate p i = some lane) (depth : ℕ) :
    (∃! x, Reads p i x) ∧
      ∃ x, inspectAt I depth i = some x ∧ CompiledAt I i x ∧ x.code = 793 ∧
        x.result.2.2.map Prod.snd = [1,1,3,3] := by
  have span : lo p ≤ i ∧ i < hi p := by
    by_contra miss
    have bad := (locate_none p i lt).mpr miss
    rw [hit] at bad
    contradiction
  have diff : i-lo p < hi p-lo p := by omega
  obtain ⟨x,found,step,digits,word⟩ :=
    Interior.sample_compiled p lt ok runs depth (i-lo p) diff
  rw [Nat.add_sub_of_le span.1] at found step
  have code := Option.some.inj (word.symm.trans (prediction p (i-lo p) lt diff))
  refine ⟨⟨lane,(locate_some p i lt lane).mp hit,?_⟩,x,found,step,code,digits⟩
  intro y hy
  exact Option.some.inj (((locate_some p i lt y).mpr hy).symm.trans hit)

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Probes

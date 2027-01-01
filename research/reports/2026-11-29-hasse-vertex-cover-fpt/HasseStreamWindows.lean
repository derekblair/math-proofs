import HasseTandemWidth
import HasseMissingRanges

/-! Start independent cursors at absolute cuts and check one original
instruction at a time inside each requested interval. Store no ledger
of observed words. The only shared input is a prediction by position. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Empty intersections impose no word test. The enclosing coverage
counter checks the direction and bounds of the submitted endpoints. -/
def checkInterval (I : Input) (a b : ℕ) (want : ℕ → ℕ) (r : ℕ × ℕ) : Bool :=
  if r.2 ≤ r.1 then true else
    let p := reach I a b r.1
    p.time == r.1 && (p.checkBlock a (r.2-r.1) want).2 == (r.2,true)

theorem check_interval (I : Input) (a b : ℕ) (want : ℕ → ℕ) (lo hi : ℕ) :
    checkInterval I a b want (lo,hi) = true ↔
      ∀ i, lo ≤ i → i < hi → (allCodes I)[i]? = some (want i) := by
  by_cases empty : hi ≤ lo
  · rw [checkInterval,ite_eq_left empty]
    exact iff_of_true rfl (fun _ left right => by omega)
  let p := reach I a b lo
  rw [checkInterval,ite_eq_right empty]
  change (p.time == lo && (p.checkBlock a (hi-lo) want).2 == (hi,true)) = true ↔ _
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
  have cut : p.time = min lo (pairedTicks I) := reach_time I a b lo
  have room (ok : ∀ i, lo ≤ i → i < hi → (allCodes I)[i]? = some (want i)) :
      hi ≤ pairedTicks I := by
    have lt := (List.getElem?_eq_some_iff.mp (ok (hi-1) (by omega) (by omega))).1
    rw [(capture_all I).2] at lt
    omega
  constructor
  · rintro ⟨start,pass⟩ i left right
    have spec := p.check_block a (hi-lo) want
    rw [start,Nat.add_sub_of_le (by omega : lo ≤ hi)] at spec
    have hit := (spec.mp pass).2 (i-lo) (by omega)
    rwa [Nat.add_sub_of_le left] at hit
  · intro ok
    have fits := room ok
    have start : p.time = lo := cut.trans (min_eq_left (by omega))
    refine ⟨start,?_⟩
    have spec := p.check_block a (hi-lo) want
    rw [start,Nat.add_sub_of_le (by omega : lo ≤ hi)] at spec
    exact spec.mpr ⟨fits,fun j lt => ok (lo+j) (by omega) (by omega)⟩

def checkRanges (I : Input) (a b : ℕ) (want : ℕ → ℕ) (xs : Issued.Ranges) :=
  xs.all (checkInterval I a b want)

theorem check_ranges (I : Input) (a b : ℕ) (want : ℕ → ℕ) (xs : Issued.Ranges) :
    checkRanges I a b want xs = true ↔
      ∀ i, Issued.Contains xs i → (allCodes I)[i]? = some (want i) := by
  rw [checkRanges,List.all_eq_true]
  constructor
  · rintro ok i ⟨⟨lo,hi⟩,mem,left,right⟩
    exact (check_interval I a b want lo hi).mp (ok _ mem) i left right
  · rintro ok ⟨lo,hi⟩ mem
    exact (check_interval I a b want lo hi).mpr
      (fun i left right => ok i ⟨(lo,hi),mem,left,right⟩)

/-- Arbitrary ordering, overlaps, repeated singletons and empty
intervals are permitted. A disagreement rejects the entire receipt. -/
def credited (I : Input) (a b stop : ℕ) (want : ℕ → ℕ) (xs : Issued.Ranges) :=
  if checkRanges I a b want xs then Issued.count stop xs else none

theorem credited_iff (I : Input) (a b stop n lookup : ℕ) (want : ℕ → ℕ) (xs : Issued.Ranges) :
    credited I a b stop want xs = some n ↔ Issued.count stop xs = some n ∧
      ∀ i, Issued.Contains xs i → ∃ x, inspectAt I lookup i = some x ∧
        CompiledAt I i x ∧ x.code = want i := by
  have eq : credited I a b stop want xs = some n ↔
      Issued.count stop xs = some n ∧ checkRanges I a b want xs = true := by
    unfold credited
    split <;> rename_i pass <;> simp [pass]
  rw [eq,check_ranges]
  apply and_congr_right
  intro _
  constructor
  · intro ok i mem
    have word := ok i mem
    have lt := (List.getElem?_eq_some_iff.mp word).1
    rw [(capture_all I).2] at lt
    obtain ⟨x,hit,step,same⟩ := inspect_compiled I lookup i lt
    exact ⟨x,hit,step,Option.some.inj (same.symm.trans word)⟩
  · intro ok i mem
    obtain ⟨x,hit,step,code⟩ := ok i mem
    have lt := (List.getElem?_eq_some_iff.mp step.1).1
    rw [(paired_log I).2] at lt
    obtain ⟨y,other,_,word⟩ := inspect_compiled I lookup i lt
    rw [← code,Option.some.inj (hit.symm.trans other),word]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem

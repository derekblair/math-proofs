import HasseGapConstant

/-! Read the first word just after the left cut. From that point
onwards every change is internal to the slice, even when a constant
run straddles one or both cuts. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Checkpoint
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input}

def runSlice (p q : Checkpoint I) : WordRuns :=
  ⟨p.state.acc.runs.last,q.state.acc.runs.last,q.state.acc.runs.count+1-p.state.acc.runs.count⟩

private theorem follow (xs : List ℕ) (s t : WordRuns) (z n : ℕ)
    (last : s.last = t.last) (head : t.first = some z) (diff : s.count+1 = t.count+n) :
    WordRuns.mk (some z) (xs.foldl WordRuns.one s).last
      ((xs.foldl WordRuns.one s).count+1-n) = xs.foldl WordRuns.one t := by
  induction xs generalizing s t with
  | nil =>
    obtain ⟨f,l,k⟩ := t
    change f = some z at head
    change s.last = l at last
    change s.count+1 = k+n at diff
    change WordRuns.mk (some z) s.last (s.count+1-n) = ⟨f,l,k⟩
    rw [head,last,diff,Nat.add_sub_cancel]
  | cons w xs ih =>
    simp only [List.foldl_cons]
    refine ih (s.one w) (t.one w) rfl ?_ ?_
    · obtain ⟨f,l,k⟩ := t
      change f = some z at head
      subst f
      rfl
    · simp only [WordRuns.one,last]
      omega

theorem runSlice_eq (p q : Checkpoint I) {a b : ℕ}
    (left : p.state.acc.steps = a+1) (right : q.state.acc.steps = b) (lt : a < b) :
    p.runSlice q = (((allCodes I).drop a).take (b-a)).foldl WordRuns.one WordRuns.start := by
  let ws := ((allCodes I).drop a).take (b-a)
  have fits := q.valid.le.trans_eq (paired_log I).2
  have pos : 0 < ws.length := by
    simp only [ws,List.length_take,List.length_drop,(capture_all I).2]
    omega
  have cut : (allCodes I).take b = (allCodes I).take a ++ ws :=
    (congrArg (fun k => (allCodes I).take k) (Nat.add_sub_of_le lt.le).symm).trans List.take_add
  have firstCut : (allCodes I).take (a+1) = (allCodes I).take a ++ ws.take 1 := by
    unfold ws
    rw [List.take_add,List.take_take,min_eq_left (by omega)]
  have preRuns (r : Checkpoint I) : r.state.acc.runs =
      ((allCodes I).take r.state.acc.steps).foldl WordRuns.one WordRuns.start :=
    r.valid.counts.runs_prefix
  change p.runSlice q = ws.foldl WordRuns.one WordRuns.start
  rw [runSlice,preRuns p,preRuns q,left,right,firstCut,cut]
  simp only [List.foldl_append]
  cases h : ws with
  | nil => rw [h,List.length_nil] at pos; omega
  | cons z xs =>
    let s := ((allCodes I).take a).foldl WordRuns.one WordRuns.start
    exact follow xs (s.one z) (WordRuns.start.one z) z (s.one z).count rfl rfl (Nat.add_comm _ 1)

private theorem flat_tail (xs : List ℕ) (f y n z : ℕ) (pos : 0 < n) :
    xs.foldl WordRuns.one ⟨some f,some y,n⟩ = ⟨some z,some z,1⟩ ↔
      f = z ∧ y = z ∧ n = 1 ∧ ∀ w ∈ xs, w = z := by
  induction xs generalizing y n with
  | nil => simp
  | cons w xs ih =>
    let m := n + if some y = some w then 0 else 1
    change xs.foldl WordRuns.one ⟨some f,some w,m⟩ = _ ↔ _
    rw [ih w m (by unfold m; omega),List.forall_mem_cons]
    unfold m
    by_cases eq : y = w
    · subst w
      rw [ite_eq_left rfl,Nat.add_zero]
      tauto
    · rw [ite_eq_right (fun e => eq (Option.some.inj e))]
      constructor
      · rintro ⟨_,_,bad,_⟩
        omega
      · rintro ⟨_,a,_,b,_⟩
        exact (eq (a.trans b.symm)).elim

/-- One run labelled z is equivalent to independent checks at every
position. No alphabet or frequency table is required. -/
theorem runSlice_constant_iff (p q : Checkpoint I) (z u v : ℕ) {a b : ℕ}
    (left : p.state.acc.steps = a+1) (right : q.state.acc.steps = b) (lt : a < b) :
    p.runSlice q = ⟨some z,some z,1⟩ ↔ Tandem.checkInterval I u v (fun _ => z) (a,b) = true := by
  have fits : b ≤ pairedTicks I := right.ge.trans (q.valid.le.trans_eq (paired_log I).2)
  let ws := ((allCodes I).drop a).take (b-a)
  have size : ws.length = b-a := by
    simp only [ws,List.length_take,List.length_drop,(capture_all I).2]
    omega
  rw [runSlice_eq p q left right lt,← GapFrequency.full_iff z u v fits]
  change ws.foldl WordRuns.one WordRuns.start = _ ↔ (ws.filter (· == z)).length = b-a
  rw [← size,List.length_filter_eq_length_iff]
  simp only [beq_iff_eq]
  cases h : ws with
  | nil => rw [h,List.length_nil] at size; omega
  | cons y xs =>
    change xs.foldl WordRuns.one ⟨some y,some y,1⟩ = _ ↔ _
    rw [flat_tail xs y y 1 z (by decide),List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1,h.2.2.2⟩,fun h => ⟨h.1,h.1,rfl,h.2⟩⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.Checkpoint

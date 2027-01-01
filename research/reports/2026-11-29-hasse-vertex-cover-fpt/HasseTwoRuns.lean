import HasseGapRuns

/-! At two runs there is a unique change of word. The frequency of
the first word locates that change. Endpoints and frequencies would
not suffice without the run count. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapRuns
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private theorem after_change (xs : List ℕ) (f z n x y : ℕ) (bound : 2 ≤ n)
    (eq : xs.foldl WordRuns.one ⟨some f,some z,n⟩ = ⟨some x,some y,2⟩) :
    f = x ∧ z = y ∧ n = 2 ∧ xs = List.replicate xs.length y := by
  induction xs generalizing z n with
  | nil => simpa using eq
  | cons w xs ih =>
    let m := n + if some z = some w then 0 else 1
    change xs.foldl WordRuns.one ⟨some f,some w,m⟩ = _ at eq
    obtain ⟨a,b,c,d⟩ := ih w m (by unfold m; omega) eq
    by_cases e : z = w
    · simp only [m,ite_eq_left (congrArg some e),Nat.add_zero] at c
      refine ⟨a,e.trans b,c,?_⟩
      rw [List.length_cons,List.replicate_succ,b]
      exact congrArg (List.cons y) d
    · have ne : some z ≠ some w := fun h => e (Option.some.inj h)
      simp only [m,ite_eq_right ne] at c
      omega

private theorem before_change (xs : List ℕ) (z x y : ℕ)
    (eq : xs.foldl WordRuns.one ⟨some z,some z,1⟩ = ⟨some x,some y,2⟩) :
    z = x ∧ x ≠ y ∧ ∃ i j : ℕ, xs = List.replicate i x ++ List.replicate (j+1) y := by
  induction xs with
  | nil => simp at eq
  | cons w xs ih =>
    change xs.foldl WordRuns.one
      ⟨some z,some w,1 + if some z = some w then 0 else 1⟩ = _ at eq
    by_cases e : z = w
    · subst w
      rw [ite_eq_left rfl,Nat.add_zero] at eq
      obtain ⟨a,b,i,j,split⟩ := ih eq
      refine ⟨a,b,i+1,j,?_⟩
      rw [a,split,List.replicate_succ (n := i),List.cons_append]
    · have ne : some z ≠ some w := fun h => e (Option.some.inj h)
      rw [ite_eq_right ne] at eq
      obtain ⟨a,b,_,d⟩ := after_change xs z w 2 x y le_rfl eq
      refine ⟨a,fun same => e (a.trans (same.trans b.symm)),0,xs.length,?_⟩
      rw [List.replicate_zero,List.nil_append,List.replicate_succ,b]
      exact congrArg (List.cons y) d

theorem two_runs (xs : List ℕ) (x y : ℕ)
    (eq : xs.foldl WordRuns.one WordRuns.start = ⟨some x,some y,2⟩) :
    xs = List.replicate (xs.filter (· == x)).length x ++
      List.replicate (xs.filter (· == y)).length y := by
  cases xs with
  | nil => simp [WordRuns.start] at eq
  | cons z xs =>
    obtain ⟨a,b,i,j,split⟩ := before_change xs z x y eq
    have form : z :: xs = List.replicate (i+1) x ++ List.replicate (j+1) y := by
      rw [a,split,List.replicate_succ (n := i),List.cons_append]
    rw [form]
    rw [List.filter_append,List.filter_append]
    simp [b,Ne.symm b]

/-- Recover the complete individual block from a row of the sweep
and two counts. Each count may be taken from a separate survey. -/
theorem recover {I : Input} {xs : Issued.Ranges} {stop a b x y : ℕ}
    (depth : ℕ) (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs)
    (hit : ((a,b),WordRuns.mk (some x) (some y) 2) ∈ (survey I depth stop xs).2) :
    ((allCodes I).drop a).take (b-a) =
      List.replicate (GapFrequency.occurrences I (a,b) x) x ++
      List.replicate (GapFrequency.occurrences I (a,b) y) y := by
  rw [(survey_spec I depth 0 stop xs fits order).2,
    (Reissue.replay_spec I 0 stop xs fits order).2,tabulate,Reissue.slices,List.map_map] at hit
  obtain ⟨⟨lo,hi⟩,mem,eq⟩ := List.mem_map.mp hit
  obtain ⟨_,pos,le⟩ := order.bounds mem
  change lo < hi at pos
  change hi ≤ stop at le
  let words := ((allCodes I).drop lo).take (hi-lo)
  have size : lo+words.length = hi := by
    simp only [words,List.length_take,List.length_drop,(capture_all I).2]
    omega
  change ((lo,lo+words.length),words.foldl WordRuns.one WordRuns.start) =
    ((a,b),WordRuns.mk (some x) (some y) 2) at eq
  rw [size] at eq
  obtain ⟨cuts,run⟩ := Prod.mk.inj eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj cuts
  exact two_runs words x y run

/-- Read both lengths directly from the grouped frequency table.
Other requested keys need not cover the alphabet. -/
theorem recover_bins {I : Input} {xs : Issued.Ranges} {stop a b x y m n : ℕ}
    (keys : List ℕ) (d e : ℕ) (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs)
    (hit : ((a,b),WordRuns.mk (some x) (some y) 2) ∈ (survey I d stop xs).2)
    {row : List (ℕ × ℕ)} (freq : ((a,b),row) ∈ (GapFrequency.survey I keys e stop xs).2)
    (first : (x,m) ∈ row) (last : (y,n) ∈ row) :
    ((allCodes I).drop a).take (b-a) = List.replicate m x ++ List.replicate n y := by
  rw [GapFrequency.survey_map keys e fits order] at freq
  obtain ⟨r,_,eq⟩ := List.mem_map.mp freq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rw [recover d fits order hit,((GapFrequency.bin_iff _ _ _ _).mp first).2.1,
    ((GapFrequency.bin_iff _ _ _ _).mp last).2.1]

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapRuns

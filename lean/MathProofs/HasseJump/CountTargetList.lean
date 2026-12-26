import MathProofs.HasseJump.CountTemplateWidth

/-! # Enumerating numerical targets without fixing a word length

The list order matters for the compiler's addresses. Scanning backwards
and keeping the last occurrence gives the same list as pruning after
decoding, even when equal scores have different amounts of zero padding.
-/

namespace HasseJump.CountProgram.Targets
open Binary (Word Rows value)
open HasseTreedepth Param

def numericEq (x y : Word) : Bool :=
  (Binary.scan x y (Binary.width x y)).2.2 &&
    (Binary.scan y x (Binary.width y x)).2.2

private theorem scan_iff (x y : Word) :
    (Binary.scan x y (Binary.width x y)).2.2 = true ↔ value x ≤ value y := by
  rw [Binary.scan_le,Binary.width,Binary.low,Binary.low,
    List.take_of_length_le (le_max_left x.length y.length),
    List.take_of_length_le (le_max_right x.length y.length)]

theorem numericEq_iff (x y : Word) : numericEq x y = true ↔ value x = value y := by
  rw [numericEq,Bool.and_eq_true,scan_iff,scan_iff]
  exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩

theorem pts_numericEq {M : CostModel} :
    PTS M fun q : Word × Word => numericEq q.1 q.2 := by
  have swap : PTS M fun q : Word × Word => (q.2,q.1) := PTS.snd.pair PTS.fst
  exact Binary.pts_scan.snd'.snd'.and' (swap.comp Binary.pts_scan).snd'.snd'

private abbrev Entry := State × Word

private def key (x : Entry) : Sheets.Row := (x.1,(value x.2 : ℤ))

private def same (x y : Entry) := stateEq x.1 y.1 && numericEq x.2 y.2

private theorem found (t : Rows) (x : Entry) :
    t.any (same x) = true ↔ key x ∈ t.map key := by
  simp only [List.any_eq_true,same,Bool.and_eq_true,stateEq_iff,numericEq_iff,List.mem_map]
  constructor
  · rintro ⟨y,hy,e,h⟩
    exact ⟨y,hy,Prod.ext e.symm (congrArg (fun n : ℕ => (n : ℤ)) h.symm)⟩
  · rintro ⟨y,hy,e⟩
    unfold key at e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact ⟨y,hy,a.symm,by simpa only [Int.toNat_natCast] using congrArg Int.toNat b.symm⟩

private def pushNew (t : Rows) (x : Entry) : Rows :=
  bif t.any (same x) then t else x :: t

def uniqueRows (t : Rows) : Rows := t.reverse.foldl pushNew []

private theorem unique_map (t : Rows) : (uniqueRows t).map key = (t.map key).dedup := by
  induction t with
  | nil => simp [uniqueRows]
  | cons x t ih =>
    have step : uniqueRows (x :: t) = pushNew (uniqueRows t) x := by
      simp only [uniqueRows,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have seen := found (uniqueRows t) x
    rw [ih,List.mem_dedup] at seen
    rw [step,pushNew,List.map_cons]
    by_cases h : key x ∈ t.map key
    · rw [seen.mpr h,Bool.cond_true,List.dedup_cons_of_mem h,ih]
    · have miss := Bool.eq_false_iff.mpr (mt seen.mp h)
      rw [miss,Bool.cond_false,List.map_cons,List.dedup_cons_of_notMem h,ih]

theorem unique_spec (t : Rows) :
    (uniqueRows t).map (fun e => (e.1,(value e.2 : ℤ))) =
      Sheets.targetList (Binary.decode t) := by
  rw [Sheets.targetList,Binary.decode,List.map_map]
  exact unique_map t

/-- The unconditioned optimum can be read from the retained words. -/
theorem value_best_unique (t : Rows) :
    value (Binary.best ((uniqueRows t).map Prod.snd)) = Frontier.score (Binary.decode t) := by
  have numbers (xs : Rows) :
      (xs.map Prod.snd).map value = (xs.map key).map (fun r => r.2.toNat) := by
    simp only [List.map_map,Function.comp_def,key,Int.toNat_natCast]
  have decoded : (Binary.decode t).map Prod.snd = (t.map Prod.snd).map value := by
    simp only [Binary.decode,List.map_map,Function.comp_def]
  have mem (n : ℕ) : n ∈ ((uniqueRows t).map Prod.snd).map value ↔
      n ∈ ((Binary.decode t).map Prod.snd).toFinset := by
    rw [List.mem_toFinset,decoded,numbers,numbers,unique_map]
    simp only [List.mem_map,List.mem_dedup]
  rw [Binary.value_best,Frontier.score]
  exact le_antisymm (maxList_le fun n h => Finset.le_sup (f := id) ((mem n).mp h))
    (Finset.sup_le fun n h => le_maxList_of_mem ((mem n).mpr h))

private theorem fold_size (t : Rows) : csize (t.foldl pushNew []) ≤ csize t := by
  induction t using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton t x ih =>
    have h := csize_append t [x]
    rw [csize_cons,csize_nil] at h
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,pushNew]
    cases (t.foldl pushNew []).any (same x) with
    | false => rw [Bool.cond_false,csize_cons]; omega
    | true => rw [Bool.cond_true]; omega

private theorem pts_push {M : CostModel} :
    PTS M fun q : Unit × Rows × Entry => pushNew q.2.1 q.2.2 := by
  have eq : PTS M fun q : (Unit × Rows × Entry) × Entry =>
      same q.1.2.2 q.2 :=
    (pts_stateEq PTS.fst.snd'.snd'.fst' PTS.snd.fst').and'
      ((PTS.fst.snd'.snd'.snd'.pair PTS.snd.snd').comp pts_numericEq)
  exact PTS.cond' (pts_anyB PTS.snd.fst' eq) PTS.snd.fst'
    (PTS.cons' PTS.snd.snd' PTS.snd.fst')

theorem pts_unique {M : CostModel} : PTS M uniqueRows := by
  have rev : PTS M fun t : Rows => t.reverse := Frontier.pts_reverse PTS.ident
  refine CountWord.pts_fold (fun _ : Unit => pushNew) pts_push (PTS.const ())
    (PTS.const ([] : Rows)) rev rev.2 ?_
  intro t i _
  refine (fold_size _).trans ?_
  have h := csize_append (t.reverse.take i) (t.reverse.drop i)
  rw [List.take_append_drop,csize_list (t.reverse.drop i)] at h
  omega

end HasseJump.CountProgram.Targets

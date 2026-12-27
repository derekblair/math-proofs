import MathProofs.HasseJump.ThinProjection

/-! # A hitting word from the numbered optimal list

A row reads at most one table entry, from the first set whose two local
witnesses survived. Scanning for such a set needs only the original
diagonals of the six-cycle order.
-/

namespace HasseJump.Thin.Grid
open Finset SixCycle

def pairStart (q c r : ℕ) := 2*q+1 + 2*(c*q+r)

def candidates (g : RawGrid) (d : List ℕ) (r : ℕ) :=
  (List.range g.2.1).filter fun c =>
    let i := pairStart g.1 c r
    !decide (i ∈ d.toFinset) && !decide (i+1 ∈ d.toFinset)

def chooseAt (g : RawGrid) (d : List ℕ) (r : ℕ) :=
  let c := (candidates g d r).getD 0 g.2.1
  let j := (g.2.2.getD c []).getD r 0
  bif decide (c < g.2.1) then (bif decide (j = 0) then r else j-1) else r

def letters (g : RawGrid) (d : List ℕ) := (List.range g.1).map (chooseAt g d)

def checkWord (g : RawGrid) (w : List ℕ) :=
  (List.range g.2.1).all fun c => (List.range g.1).any fun r =>
    decide ((g.2.2.getD c []).getD r 0 = w.getD r 0 + 1)

variable (x : Grid)

def word (l : List ℕ) := letters x.raw (deletions x.build.n l)

def testOrder (l : List ℕ) := checkWord x.raw (x.word l)

theorem mem_candidates (d : List ℕ) (r : Fin x.q) (c : Fin x.m) :
    c.val ∈ candidates x.raw d r.val ↔ c ∈ demands (x.leftOver d) r := by
  have lt : c.val < x.raw.2.1 := c.isLt
  simp only [candidates,List.mem_filter,List.mem_range,lt,true_and,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_false_iff_not,List.mem_toFinset,demands,mem_filter,
    mem_univ,mem_leftOver,labels_local,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,
    pairStart,show x.raw.1 = x.q from rfl]

private theorem first_candidate (d : List ℕ) (r : Fin x.q)
    (h : (demands (x.leftOver d) r).Nonempty) :
    (candidates x.raw d r.val).getD 0 x.raw.2.1 =
      ((demands (x.leftOver d) r).min' h).val := by
  let S := demands (x.leftOver d) r
  let c := S.min' h
  have hc : c.val ∈ candidates x.raw d r.val :=
    (x.mem_candidates d r c).mpr (min'_mem S h)
  have ord : (candidates x.raw d r.val).Pairwise (· ≤ ·) :=
    (List.pairwise_le_range (n := x.raw.2.1)).sublist List.filter_sublist
  cases e : candidates x.raw d r.val with
  | nil => simp [e] at hc
  | cons i rest =>
    have hi : i ∈ candidates x.raw d r.val := by rw [e]; exact List.mem_cons_self
    have lt : i < x.m := List.mem_range.mp (List.mem_filter.mp hi).1
    have lower : c.val ≤ i := min'_le S ⟨i,lt⟩ ((x.mem_candidates d r ⟨i,lt⟩).mp hi)
    rw [e] at hc ord
    change i = c.val
    rcases List.mem_cons.mp hc with eq | tail
    · exact eq.symm
    · exact le_antisymm ((List.pairwise_cons.mp ord).1 _ tail) lower

theorem chooseAt_eq (d : List ℕ) (r : Fin x.q) :
    chooseAt x.raw d r.val = (assign x.cells (x.leftOver d) r).val := by
  dsimp only [chooseAt]
  rw [assign]
  by_cases h : (demands (x.leftOver d) r).Nonempty
  · let c := (demands (x.leftOver d) r).min' h
    have lt : c.val < x.raw.2.1 := c.isLt
    rw [dite_eq_left h,x.first_candidate d r h,decide_eq_true lt,Bool.cond_true,
      x.read_cell c r,column]
    cases x.cells c r with
    | none => rfl
    | some j =>
      change (bif decide (j.val+1 = 0) then r.val else j.val+1-1) = j.val
      simp
  · have empty : candidates x.raw d r.val = [] := by
      cases e : candidates x.raw d r.val with
      | nil => rfl
      | cons i rest =>
        have hi : i ∈ candidates x.raw d r.val := by rw [e]; exact List.mem_cons_self
        have lt : i < x.m := List.mem_range.mp (List.mem_filter.mp hi).1
        exact (h ⟨⟨i,lt⟩,(x.mem_candidates d r ⟨i,lt⟩).mp hi⟩).elim
    rw [dite_eq_right h,empty]
    simp

theorem word_eq (l : List ℕ) :
    x.word l = (List.finRange x.q).map fun r =>
      (assign x.cells (x.leftOver (deletions x.build.n l)) r).val := by
  rw [word,letters,show x.raw.1 = x.q from rfl,← List.map_coe_finRange_eq_range,List.map_map]
  exact List.map_congr_left fun r _ => x.chooseAt_eq _ r

theorem checkWord_eq (f : Fin x.q → Fin x.q) :
    checkWord x.raw ((List.finRange x.q).map fun r => (f r).val) = true ↔
      ∀ c, ∃ r, x.cells c r = some (f r) := by
  have cell (c : Fin x.m) (r : Fin x.q) :
      (x.raw.2.2.getD c.val []).getD r.val 0 =
        ((List.finRange x.q).map fun i => (f i).val).getD r.val 0 + 1 ↔
      x.cells c r = some (f r) := by
    have h : r.val < (List.finRange x.q).length := by simp
    rw [x.read_cell,getD_map _ _ h,List.getElem_finRange]
    cases x.cells c r <;> simp [Fin.val_inj]
  rw [checkWord,List.all_eq_true]
  constructor
  · intro h c
    obtain ⟨i,hi,eq⟩ := List.any_eq_true.mp (h c.val (List.mem_range.mpr c.isLt))
    let r : Fin x.q := ⟨i,List.mem_range.mp hi⟩
    exact ⟨r,(cell c r).mp (of_decide_eq_true eq)⟩
  · intro h j hj
    let c : Fin x.m := ⟨j,List.mem_range.mp hj⟩
    obtain ⟨r,hr⟩ := h c
    exact List.any_eq_true.mpr ⟨r.val,List.mem_range.mpr r.isLt,decide_eq_true ((cell c r).mpr hr)⟩

/-- The returned word has q legal digits even on no-instances. -/
theorem recover_word {l : List (Fin x.build.target.N)}
    (hl : l ∈ minJumpExts (R := x.build.target.rel) univ) :
    ∃ f : Fin x.q → Fin x.q, x.word (l.map Fin.val) =
        (List.finRange x.q).map (fun r => (f r).val) ∧
      (Hits x.cells ↔ ∀ c, ∃ r, x.cells c r = some (f r)) := by
  obtain ⟨dag,size⟩ := x.leftOver_optimal hl
  let f := assign x.cells (x.leftOver (deletions x.build.n (l.map Fin.val)))
  refine ⟨f,x.word_eq _,fun yes => assign_hits dag ?_,fun h => ⟨f,h⟩⟩
  exact (size.trans ((hits_iff_max x.cells).mp yes)).ge

theorem testOrder_eq {l : List (Fin x.build.target.N)}
    (hl : l ∈ minJumpExts (R := x.build.target.rel) univ) :
    x.testOrder (l.map Fin.val) = x.answer := by
  obtain ⟨f,eq,accepts⟩ := x.recover_word hl
  apply Bool.eq_iff_iff.mpr
  rw [testOrder,eq,x.checkWord_eq f,x.answer_true]
  exact accepts.symm

end HasseJump.Thin.Grid

import MathProofs.HasseJump.BagOutputSize
import MathProofs.HasseJump.WitnessRows

/-! # Reading bag entries and covering edges on a numerical tape

The scans use only the second component of each record. Both leaves
and internal bags can witness edges. Connectivity and tree shape are
checked separately.
-/

namespace HasseJump.Frontier.BagTree
open HasseTreedepth Param Transfer.Traversal.WitnessRows

def inRange (n : ℕ) (w : Tape) : Bool :=
  w.all fun e => e.2.all fun i => decide (i < n)

theorem inRange_iff (n : ℕ) (w : Tape) :
    inRange n w = true ↔ ∀ e ∈ w, ∀ i ∈ e.2, i < n := by
  simp only [inRange,List.all_eq_true,decide_eq_true_eq]

/-- Every nonempty lookup comes from a record, even when several
positions carry identical bags. Off-tree lookups are empty. -/
theorem record_or_empty {V : Type} (f : V → ℕ) (T : BagTree V) (p : Path) :
    T.look p = [] ∨ ∃ e ∈ write f T, e.2 = (T.look p).map f := by
  induction T generalizing p with
  | tip b =>
    cases p with
    | nil => exact .inr ⟨(true,b.map f),List.mem_singleton.mpr rfl,rfl⟩
    | cons => exact .inl rfl
  | fork b l r il ir =>
    cases p with
    | nil => exact .inr ⟨(false,b.map f),(mem_fork f).mpr (.inr rfl),rfl⟩
    | cons a p =>
      cases a
      · rcases il p with h | ⟨e,m,h⟩
        · exact .inl h
        · exact .inr ⟨e,(mem_fork f).mpr (.inl (.inl m)),h⟩
      · rcases ir p with h | ⟨e,m,h⟩
        · exact .inl h
        · exact .inr ⟨e,(mem_fork f).mpr (.inl (.inr m)),h⟩

def cleanRows (w : Tape) : Bool :=
  w.all fun e => avoids (fun i j => decide (i = j)) e.2

theorem cleanRows_iff {n : ℕ} (T : BagTree (Fin n)) :
    cleanRows (write Fin.val T) = true ↔ ∀ p, (T.look p).Nodup := by
  have row (b : List (Fin n)) :
      avoids (fun i j => decide (i = j)) (b.map Fin.val) = true ↔ b.Nodup := by
    rw [avoids_iff,List.pairwise_map]
    simp only [decide_eq_true_eq,Fin.val_inj] <;> rfl
  rw [cleanRows,List.all_eq_true]
  constructor
  · intro h p
    rcases record_or_empty Fin.val T p with z | ⟨e,m,eq⟩
    · rw [z]
      exact List.nodup_nil
    · have ok := h e m
      rwa [eq,row] at ok
  · intro h e m
    obtain ⟨p,eq⟩ := record_at Fin.val m
    rw [eq,row]
    exact h p

def covered (P : Poset) (w : Tape) : Bool :=
  let g := coverRows P.code
  let vs := List.range P.code.N
  vs.all fun i => vs.all fun j =>
    !(entry g i j || entry g j i) ||
      w.any fun e => decide (i ∈ e.2) && decide (j ∈ e.2)

private theorem together {n : ℕ} (T : BagTree (Fin n)) (x y : Fin n) :
    ((write Fin.val T).any fun e => decide (x.val ∈ e.2) && decide (y.val ∈ e.2)) = true ↔
      ∃ p, x ∈ T.look p ∧ y ∈ T.look p := by
  have mem (a : Fin n) (b : List (Fin n)) : a.val ∈ b.map Fin.val ↔ a ∈ b := by
    simp only [List.mem_map,Fin.val_inj,exists_eq_right]
  simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨e,m,h⟩
    obtain ⟨p,eq⟩ := record_at Fin.val m
    rw [eq,mem,mem] at h
    exact ⟨p,h⟩
  · rintro ⟨p,hx,hy⟩
    rcases record_or_empty Fin.val T p with z | ⟨e,m,eq⟩
    · rw [z] at hx
      exact (List.not_mem_nil hx).elim
    · refine ⟨e,m,?_⟩
      rw [eq,mem,mem]
      exact ⟨hx,hy⟩

private theorem all_indices {n : ℕ} (f : ℕ → Bool) :
    (List.range n).all f = true ↔ ∀ x : Fin n, f x.val = true := by
  simp only [List.all_eq_true,List.mem_range]
  exact ⟨fun h x => h x.val x.isLt,fun h i hi => h ⟨i,hi⟩⟩

theorem covered_iff (P : Poset) (T : BagTree (Fin P.code.N)) :
    covered P (write Fin.val T) = true ↔
      ∀ x y, HasseAdj P.code.rel x y → ∃ p, x ∈ T.look p ∧ y ∈ T.look p := by
  have edge (x y : Fin P.code.N) :
      (entry (coverRows P.code) x.val y.val || entry (coverRows P.code) y.val x.val) = true ↔
        HasseAdj P.code.rel x y := by
    simp only [Bool.or_eq_true,entry_coverRows,coversB_eq_true,HasseAdj]
  have test (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
    cases a <;> cases b <;> decide
  simp only [covered,all_indices,test,edge,together]

end HasseJump.Frontier.BagTree

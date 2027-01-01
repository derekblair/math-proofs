import MathProofs.HasseJump.BagShort

/-! # Checking an induced region on a numerical bag tape

All edges come from the original Hasse diagram. Restricting the
order before taking covers could introduce spurious edges.
-/

namespace HasseJump.Frontier.Exact
open HasseTreedepth Param Finset BagTree

def insideRows (u : List ℕ) (w : Tape) : Bool :=
  w.all fun e => e.2.all fun i => decide (i ∈ u)

def homes (u : List ℕ) (w : Tape) : Bool :=
  u.all fun i => connected ((scan i w).2.getD 0 (tipSignal false))

def induced (P : Poset) (u : List ℕ) (w : Tape) : Bool :=
  let g := coverRows P.code
  u.all fun i => u.all fun j =>
    !(entry g i j || entry g j i) ||
      w.any fun e => decide (i ∈ e.2) && decide (j ∈ e.2)

def regionBit (P : Poset) (u : List ℕ) (w : Tape) : Bool :=
  (shapeBit w && inRange P.code.N w) &&
    ((cleanRows w && insideRows u w) && (homes u w && induced P u w))

variable {n : ℕ}

private theorem val_mem (x : Fin n) (l : List (Fin n)) :
    x.val ∈ l.map Fin.val ↔ x ∈ l := by
  simp only [List.mem_map,Fin.val_inj,exists_eq_right]

private theorem inside_iff (u : List (Fin n)) (T : BagTree (Fin n)) :
    insideRows (u.map Fin.val) (write Fin.val T) = true ↔
      ∀ x p, x ∈ T.look p → x ∈ u.toFinset := by
  simp only [insideRows,List.all_eq_true,decide_eq_true_eq,List.mem_toFinset]
  constructor
  · intro h x p hx
    rcases record_or_empty Fin.val T p with z | ⟨e,m,eq⟩
    · rw [z] at hx
      exact (List.not_mem_nil hx).elim
    apply (val_mem x u).mp
    apply h e m
    rw [eq,val_mem]
    exact hx
  · intro h e he i hi
    obtain ⟨p,eq⟩ := record_at Fin.val he
    rw [eq] at hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact (val_mem x u).mpr (h x p hx)

private theorem homes_iff (u : List (Fin n)) (T : BagTree (Fin n)) :
    homes (u.map Fin.val) (write Fin.val T) = true ↔
      ∀ x ∈ u.toFinset, ∃ p, Home T x p := by
  have eq (x : Fin n) :
      connected ((scan x.val (write Fin.val T)).2.getD 0 (tipSignal false)) = true ↔
        ∃ p, Home T x p := by
    rw [scan_write]
    exact connected_iff x T
  simp only [homes,List.all_eq_true,List.forall_mem_map,eq,List.mem_toFinset]

variable (P : Poset)

private theorem induced_iff (u : List (Fin P.code.N)) (T : BagTree (Fin P.code.N)) :
    induced P (u.map Fin.val) (write Fin.val T) = true ↔
      ∀ x ∈ u.toFinset, ∀ y ∈ u.toFinset, HasseAdj P.code.rel x y →
        ∃ p, x ∈ T.look p ∧ y ∈ T.look p := by
  have edge (x y : Fin P.code.N) :
      (entry (coverRows P.code) x.val y.val || entry (coverRows P.code) y.val x.val) = true ↔
        HasseAdj P.code.rel x y := by
    simp only [Bool.or_eq_true,entry_coverRows,coversB_eq_true,HasseAdj]
  have test (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
    cases a <;> cases b <;> decide
  simp only [induced,List.all_eq_true,List.forall_mem_map,test,edge,together,List.mem_toFinset]

theorem regionBit_iff (u : List (Fin P.code.N)) (w : Tape) :
    regionBit P (u.map Fin.val) w = true ↔
      ∃ T : BagTree (Fin P.code.N), w = write Fin.val T ∧
        CoversRegion (HasseAdj P.code.rel) T u.toFinset := by
  rw [regionBit,Bool.and_eq_true,shape_range_iff]
  constructor
  · rintro ⟨⟨T,rfl⟩,h⟩
    simp only [Bool.and_eq_true,cleanRows_iff,inside_iff,homes_iff,induced_iff] at h
    exact ⟨T,rfl,h.1.1,h.1.2,h.2.1,h.2.2⟩
  · rintro ⟨T,rfl,h⟩
    refine ⟨⟨T,rfl⟩,?_⟩
    simp only [Bool.and_eq_true,cleanRows_iff,inside_iff,homes_iff,induced_iff]
    exact ⟨⟨h.distinct,h.inside⟩,h.home,h.edge⟩

end HasseJump.Frontier.Exact

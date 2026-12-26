import MathProofs.HasseJump.ExtremaRun
import MathProofs.HasseJump.Relabel

/-! # From signed expression tables to required subsets and the jump number -/
namespace HasseJump.Extrema
open Finset Sheets Clique HasseTreedepth Param
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]

def histogram (t : Term V K) (j : ℕ) : ℤ :=
  if h : Nonempty V then
    letI : Nonempty V := h
    letI : Nonempty K := ⟨t.color (Classical.choice h)⟩
    polarity (Fintype.card V) *
      read (table t (fun _ _ => False) false) (fun _ n => if n = j then 1 else 0)
  else if j = 0 then 1 else 0

def best (t : Term V K) : ℕ :=
  ((range (Fintype.card V+1)).filter fun j => 0 < histogram t j).sup id

def jumps (t : Term V K) := Fintype.card V - 1 - best t

variable {t : Term V K} {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]

omit [IsStrictOrder V lt] in
theorem active_root (h : t.Presents true (Covers lt)) :
    active t (fun _ _ => False) = coversB lt := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp [active_iff,h.2.1,h.2.2,coversB_eq_true]

omit [DecidableEq V] in
theorem root_entry [Nonempty V] (A : Finset V) (c : V → K) (E : Arcs V)
    (f : V → ℕ) (j : ℕ) :
    entry A c E f (fun _ n => if n = j then 1 else 0) =
      observe E (fun T => if cardRel T = j then 1 else 0) f := by
  have ok : Good E f ↔ Real E (tied E f) f := by
    rw [good_iff,legal_iff]
    exact and_iff_left (fun _ _ _ => trivial)
  simp only [entry,observe,ok]

/-- For any ranked arc relation the table counts its feasible selections.
The interpretation as required bumps additionally needs the cover relation. -/
theorem histogram_ranked {E : Arcs V} (h : t.Presents true (fun x y => E x y = true))
    (d : V → ℕ) (hd : ∀ x y, E x y = true → d x < d y) (j : ℕ) :
    histogram t j =
      ((univ.filter fun T : Arcs V => Feasible E T ∧ cardRel T = j).card : ℤ) := by
  by_cases hv : Nonempty V
  · letI : Nonempty V := hv
    letI : Nonempty K := ⟨t.color (Classical.choice hv)⟩
    have all : t.verts = univ := eq_univ_of_forall h.2.1
    have root : active t (fun _ _ => False) = E := by
      funext x y
      apply Bool.eq_iff_iff.mpr
      simp [active_iff,h.2.1,h.2.2]
    rw [histogram,dite_eq_left hv]
    change polarity (Fintype.card V) *
      read (table t (fun _ _ => False) false) (fun _ n => if n = j then 1 else 0) = _
    rw [table_total h.1,root,all,total]
    simp_rw [root_entry]
    rw [statistics d hd,sum_boole]
    apply congrArg (fun n : ℕ => (n : ℤ))
    apply congrArg Finset.card
    ext T
    simp only [mem_filter,mem_univ,true_and]
  · rw [histogram,dite_eq_right hv]
    have empty (T : Arcs V) : cardRel T = 0 := by
      rw [cardRel,card_eq_zero]
      exact eq_empty_of_forall_notMem fun p _ => hv ⟨p.1⟩
    have feas : Feasible E noArcs :=
      ⟨fun x => (hv ⟨x⟩).elim,fun x => (hv ⟨x⟩).elim,fun x => (hv ⟨x⟩).elim,
        fun _ => 0,fun x => (hv ⟨x⟩).elim⟩
    by_cases e : j = 0
    · have one : (univ.filter fun T : Arcs V => Feasible E T ∧ cardRel T = j) =
          {noArcs} := by
        ext T
        have a : T = noArcs := funext fun x => (hv ⟨x⟩).elim
        simp [a,feas,empty,e]
      rw [one,ite_eq_left e,card_singleton,Nat.cast_one]
    · simp [empty,Ne.symm e,e]

theorem histogram_eq (h : t.Presents true (Covers lt)) (j : ℕ) :
    histogram t j =
      ((univ.filter fun T : Arcs V => Feasible (coversB lt) T ∧ cardRel T = j).card : ℤ) := by
  obtain ⟨d,hd⟩ := coversB_labelable (lt := lt)
  refine histogram_ranked ?_ d hd j
  exact ⟨h.1,h.2.1,fun x y => (h.2.2 x y).trans (coversB_eq_true lt).symm⟩

theorem positive (h : t.Presents true (Covers lt)) (j : ℕ) :
    0 < histogram t j ↔ ∃ T, Feasible (coversB lt) T ∧ cardRel T = j := by
  rw [histogram_eq h]
  have pos (a : ℕ) : 0 < (a : ℤ) ↔ 0 < a := by omega
  rw [pos,card_pos]
  simp only [Finset.Nonempty,mem_filter,mem_univ,true_and]

theorem best_eq (h : t.Presents true (Covers lt)) :
    best t = maxBumps (R := lt) univ := by
  unfold best
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    obtain ⟨T,a,e⟩ := (positive h j).mp (mem_filter.mp hj).2
    exact e.ge.trans (cardRel_le_maxBumps a)
  · obtain ⟨T,a,e⟩ := exists_feasible_of_maxBumps (lt := lt)
    have bound : maxBumps (R := lt) univ < Fintype.card V + 1 := by
      have m := maxBumps_le_card_sub (R := lt) (univ : Finset V)
      rw [card_univ] at m
      omega
    exact Finset.le_sup (f := id)
      (mem_filter.mpr ⟨mem_range.mpr bound,(positive h _).mpr ⟨T,a,e⟩⟩)

theorem jump_eq {P : Poset} {u : Term (Fin P.code.N) K}
    (h : u.Presents true (Covers P.code.rel)) : jumps u = jumpNumber P := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  rw [jumps,best_eq h,Fintype.card_fin,jumpNumber]

theorem undirected {k : ℕ} {u : Term V (Fin k)} (h : u.Presents false (und (Covers lt))) :
    best (orient lt u) = maxBumps (R := lt) univ ∧
      ∀ j, histogram (orient lt u) j =
        ((univ.filter fun T : Arcs V => Feasible (coversB lt) T ∧ cardRel T = j).card : ℤ) :=
  ⟨best_eq (orient_correct h).1,histogram_eq (orient_correct h).1⟩

end
end HasseJump.Extrema

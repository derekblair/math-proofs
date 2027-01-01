import MathProofs.DyadicRank.MomentEmitSource

/-! For the full formula every nontrivial host attains the index
bound. A source alone follows the rightmost branch all the way down.
This is a statement about the chosen evaluation order. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Finset
open MomentShore (build child need program)
open Sieve.Pinned (Role)
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I]

set_option maxHeartbeats 1000000 in
theorem witness (N : V → List V) (E : I → I → Prop) (i : I) (he : ∀ j, ¬E j i)
    (d : ℕ) (vs : List V) (A : Finset I) (hn : 0 < vs.length) (hi : i ∈ A)
    (h₀ : d = 0 → A = {i}) :
    ∃ x ∈ vs.toFinset, ∀ M : I → V → Prop, M i x → 3*d+2 ≤ (build N E d vs A M).peak := by
  induction d generalizing vs A with
  | zero =>
    rw [h₀ rfl]
    cases vs with
    | nil => simp at hn
    | cons x xs =>
      have hx : x ∈ (x :: xs).toFinset := by simp
      exact ⟨x,hx,fun _ hm => tip_attained N E he hx hm⟩
  | succ d ih =>
    have hr : 0 < (right vs).length := by simp only [right,List.length_drop]; omega
    let B := A.erase i
    have hb : B ∈ A.powerset := mem_powerset.mpr (erase_subset _ _)
    have hc : A \ B = {i} := by
      ext j
      unfold B
      rw [mem_sdiff,mem_erase,mem_singleton]
      constructor
      · rintro ⟨hj,h⟩
        by_contra heq
        exact h ⟨heq,hj⟩
      · rintro rfl
        exact ⟨hi,fun h => h.1 rfl⟩
    have hir : i ∈ A \ B := by rw [hc]; exact mem_singleton_self i
    obtain ⟨x,hx,hp⟩ := ih (right vs) (A \ B) hr hir (fun _ => hc)
    have hx' : x ∈ vs.toFinset := by
      rw [← Sparse.partition vs]
      exact mem_union_right _ hx
    obtain ⟨u,hu,ht⟩ := source_slate N (B := B) (s := (left vs).toFinset) hx hir
    refine ⟨x,hx',fun M hm => ?_⟩
    have hm' : child N E M (left vs).toFinset B u i x :=
      ⟨hm,ht,fun j _ h => (he j h).elim⟩
    have ha : A ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i,hi⟩
    rw [build,ite_eq_right ha,show 3*(d+1)+2 = 3*d+2+1+1+1 by omega]
    refine le_trans ?_ (member_peak hb _)
    refine Nat.succ_le_succ (le_trans ?_ (member_peak hu _))
    exact Nat.succ_le_succ ((Nat.succ_le_succ (hp _ hm')).trans (le_max_right _ _))

theorem program_tight {n : ℕ} (o : Order (Fin n)) (N : Route.Input n) (p : ℕ) (hn : 2 ≤ n) :
    (program o N p).peak = 3*depth o+2 := by
  have hd : depth o ≠ 0 := by
    intro h
    have hb : o.vertices.length ≤ 2^depth o := Nat.le_pow_clog (by decide) _
    rw [h,pow_zero,Arena.length_eq] at hb
    omega
  have hv : 0 < o.vertices.length := by rw [Arena.length_eq]; omega
  let i : Role p := .inl false
  have he : ∀ j, ¬need p j i := by simp [need,i]
  obtain ⟨_,_,h⟩ := witness N (need p) i he (depth o) o.vertices univ hv (mem_univ i)
    (fun e => (hd e).elim)
  refine Nat.le_antisymm (program_peak o N p) ?_
  rw [program,ite_eq_right (show n ≠ 0 by omega)]
  exact h (fun _ _ => True) trivial

theorem program_tiny {n : ℕ} (o : Order (Fin n)) (N : Route.Input n) (p : ℕ) (hn : n ≤ 1) :
    (program o N p).peak = 0 := by
  have hd : depth o = 0 := Nat.eq_zero_of_le_zero
    (Nat.clog_le_of_le_pow (show o.vertices.length ≤ 2^0 by rw [Arena.length_eq,pow_zero]; exact hn))
  have hu : (univ : Finset (Role p)) ≠ ∅ := nonempty_iff_ne_empty.mp ⟨.inl false,mem_univ _⟩
  have hc : (univ : Finset (Role p)).card ≠ 1 := by
    simp only [card_univ,Role,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    omega
  unfold program
  split
  · rfl
  · simp only [MomentShore.formula,hd,build,MomentShore.tip,ite_eq_right hu,ite_eq_right hc,Tape.Formula.peak]

end DyadicRank.MomentEmit

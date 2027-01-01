import MathProofs.HasseJump.RankPeel
import MathProofs.HasseJump.Contraction

/-! # The signed mass of strict constraints between equality classes -/
namespace HasseJump.Sheets
open Finset URMTreewidth SignedBags
open scoped Classical

variable {V K : Type} [DecidableEq V] (key : V → K) (R : K → K → Prop)

def Respects (D : Finset V) (f : V → ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, (key x = key y → f x = f y) ∧ (R (key x) (key y) → f x < f y)

noncomputable def above (k : K) (B : Finset V) := B.filter fun y => R k (key y)

theorem source_factor {C B D : Finset V} {k : K}
    (cover : C ∪ B = D) (onC : ∀ x ∈ C, key x = k)
    (off : ∀ x ∈ B, key x ≠ k) (src : ∀ x ∈ D, ¬ R (key x) k)
    (f g : V → ℕ) (u : Same B f g) :
    Respects key R D f ↔ Respects key R B g ∧ First C (above key R k B) f := by
  have l : C ⊆ D := by rw [← cover]; exact subset_union_left
  have r : B ⊆ D := by rw [← cover]; exact subset_union_right
  constructor
  · intro h
    refine ⟨fun x hx y hy => ?_,fun x hx y hy => ?_,fun x hx y hy => ?_⟩
    · have t := h x (r hx) y (r hy)
      exact ⟨fun a => (u.eq hx hy).mp (t.1 a),fun a => (u.lt hx hy).mp (t.2 a)⟩
    · exact (h x (l hx) y (l hy)).1 ((onC _ hx).trans (onC _ hy).symm)
    · obtain ⟨yb,edge⟩ := mem_filter.mp hy
      exact (h x (l hx) y (r yb)).2 (by rw [onC x hx]; exact edge)
  · rintro ⟨h,t⟩ x hx y hy
    have no (a : y ∈ C) : ¬ R (key x) (key y) := by rw [onC y a]; exact src x hx
    rw [← cover,mem_union] at hx hy
    rcases hx with a|a <;> rcases hy with b|b
    · exact ⟨fun _ => t.1 x a y b,fun e => (no b e).elim⟩
    · refine ⟨fun e => (off y b (e.symm.trans (onC x a))).elim,fun e => ?_⟩
      exact t.2 x a y (mem_filter.mpr ⟨b,by rwa [← onC x a]⟩)
    · exact ⟨fun e => (off x a (e.trans (onC y b))).elim,fun e => (no b e).elim⟩
    · exact ⟨fun e => (u.eq a b).mpr ((h x a y b).1 e),
        fun e => (u.lt a b).mpr ((h x a y b).2 e)⟩

theorem integral_empty (F : (V → ℕ) → ℤ) :
    integral ∅ F = F (fun _ => 0) := by
  let a : WeakOrder ↥(∅ : Finset V) := WeakOrder.ofIsEmpty
  have e : rank a = fun _ => 0 := by funext x; simp [rank]
  unfold integral
  rw [sum_eq_single_of_mem a (mem_univ _) (fun b _ ne => (ne (WeakOrder.eq_ofIsEmpty b)).elim)]
  rw [e]
  exact one_mul _

theorem block_integral [DecidableEq K] (d : K → ℕ)
    (inc : ∀ x y, R x y → d x < d y) (D : Finset V) :
    integral D (fun f => if Respects key R D f then 1 else 0) =
      polarity (D.image key).card := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases ne : D.Nonempty
    · obtain ⟨z,hz,least⟩ := exists_min_image D (fun x => d (key x)) ne
      let C := D.filter fun x => key x = key z
      let B := D.filter fun x => key x ≠ key z
      have onC : ∀ x ∈ C, key x = key z := fun _ h => (mem_filter.mp h).2
      have off : ∀ x ∈ B, key x ≠ key z := fun _ h => (mem_filter.mp h).2
      have src : ∀ x ∈ D, ¬ R (key x) (key z) :=
        fun x hx e => (least x hx).not_gt (inc _ _ e)
      have cover : C ∪ B = D := by
        ext x
        simp only [C,B,mem_union,mem_filter,ne_eq]
        tauto
      have dis : Disjoint C B :=
        disjoint_left.mpr fun x a b => off x b (onC x a)
      have zc : z ∈ C := mem_filter.mpr ⟨hz,rfl⟩
      have sm : B ⊂ D :=
        ⟨filter_subset _ _,fun u => off z (u hz) rfl⟩
      have eq : D.image key = insert (key z) (B.image key) := by
        ext i
        rw [mem_insert,mem_image,mem_image]
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact or_iff_not_imp_left.mpr fun h => ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
        · rintro (rfl|⟨x,hx,rfl⟩)
          · exact ⟨z,hz,rfl⟩
          · exact ⟨x,sm.1 hx,rfl⟩
      have fresh : key z ∉ B.image key := by
        intro h
        obtain ⟨x,hx,e⟩ := mem_image.mp h
        exact off x hx e
      have sub : above key R (key z) B ⊆ B := filter_subset _ _
      rw [peel cover ⟨z,zc⟩ dis sub _ _ (source_factor key R cover onC off src),
        ih B sm,eq,card_insert_of_notMem fresh,polarity_add]
      rw [show polarity 1 = -1 by norm_num [polarity],mul_neg_one]
    · rw [not_nonempty_iff_eq_empty.mp ne,integral_empty]
      simp [Respects,polarity]

variable {E S : V → V → Bool}

omit [DecidableEq V] in
theorem respects_iff [Fintype V] (sub : ∀ x y, S x y → E x y) (f : V → ℕ) :
    Respects (blockOf S) (blockEdge E S) univ f ↔ LabelOk E S f := by
  constructor
  · intro h x y e
    have t := h x (mem_univ _) y (mem_univ _)
    exact ⟨fun a => t.1 (Quot.sound a),fun a => t.2 ⟨x,y,rfl,rfl,e,a⟩⟩
  · intro h x _ y _
    let p : Block S → ℕ := Quot.lift f (fun a b e => (h a b (sub a b e)).1 e)
    refine ⟨fun e => congrArg p e,?_⟩
    rintro ⟨a,b,ha,hb,e,no⟩
    exact lt_of_eq_of_lt (congrArg p ha.symm)
      (lt_of_lt_of_eq ((h a b e).2 no) (congrArg p hb))

end HasseJump.Sheets

import CubicRatioActual
import Mathlib.Data.List.Nodup

namespace OrderTwoSlit.General
open OrderTwoRecover

variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

def gapExpr (g : Nat) (x : F) : F :=
  if g=1 then T x-x else if g=2 then T (T x)-x else T (T (T x))-x

def antiFree : Prop := Function.Injective (fun x : F => T x+x)

theorem gap_two_eq_map (x : F) :
    T (T x)-x = T (difference T x)+difference T x := by
  simp only [difference,map_sub]; abel

theorem gap_two_determines (anti : antiFree T) {x y : F}
    (e : T (T x)-x = T (T y)-y) :
    difference T x=difference T y := by
  rw [gap_two_eq_map T, gap_two_eq_map T] at e
  exact anti e

theorem anti_ne_of_antifree (anti : antiFree T) {x : F} (hn : x≠0) : T x ≠ -x := by
  intro e
  have hp : T x+x=T 0+0 := by rw [e,map_zero,neg_add_cancel,add_zero]
  exact hn (anti hp)

theorem square_nonfixed (anti : antiFree T) {x : F} (hn : T x≠x) : T (T x) ≠ x := by
  intro e
  have h : T (T x)-x=T (T 0)-0 := by simp [e]
  have d := gap_two_determines T anti h
  exact hn (sub_eq_zero.mp (by simpa [difference] using d))

theorem affine_neq_fixed (a : F) (proper : ∀ z, difference T z ≠ a) (x : F) :
    (affine T a).run x ≠ x := by
  intro e
  change T x+a=x at e
  apply proper (-x)
  calc
    _ = x-T x := by simp only [difference,map_neg]; abel
    _ = (T x+a)-T x := congrArg (fun z => z-T x) e.symm
    _ = _ := by abel

theorem affine_square_neq_fixed
    (anti : antiFree T) (a : F) (proper : ∀ z, difference T z ≠ a) (x : F) :
    (affine T a).run ((affine T a).run x) ≠ x := by
  intro e
  let d := (affine T a).run x-x
  have q : T d+d=T 0+0 := by
    change T (T x+a)+a=x at e
    have h : T (T x+a)+a-x=0 := sub_eq_zero.mpr e
    calc
      _ = T (T x+a)+a-x := by change T (T x+a-x)+(T x+a-x)=_; simp only [map_sub]; abel
      _ = 0 := h
      _ = _ := by simp
  exact affine_neq_fixed T a proper x (sub_eq_zero.mp (anti q))

theorem determine_third_displacement (anti : antiFree T)
    {g : Nat} (hg : g=1 ∨ g=2 ∨ g=3) {x y : F}
    (he : gapExpr T g x=gapExpr T g y) :
    gapExpr T 3 x=gapExpr T 3 y := by
  have reduce (z : F) : gapExpr T 3 z =
      T (T (difference T z))+T (difference T z)+difference T z := by
    simp [gapExpr,difference,map_sub] <;> abel
  rcases hg with rfl | rfl | rfl
  · change difference T x=difference T y at he
    rw [reduce,reduce,he]
  · have h := gap_two_determines T anti (by simpa [gapExpr] using he)
    rw [reduce,reduce,h]
  · exact he

/-- A list of at most four Laurent collision targets can be avoided by
    five distinct third displacements. The sizes of the fibers do not matter. -/
theorem avoid_list_by_third (anti : antiFree T)
    (rows : List (Nat × F)) (hlen : rows.length < 5)
    (hgap : ∀ entry ∈ rows, entry.1=1 ∨ entry.1=2 ∨ entry.1=3)
    (start : Fin 5 → F) (hinj : Function.Injective (fun i => gapExpr T 3 (start i))) :
    ∃ i, ∀ row ∈ rows, gapExpr T row.1 (start i) ≠ row.2 := by
  classical
  by_contra h
  push_neg at h
  have exists_col (i : Fin 5) : ∃ j : Fin rows.length,
      gapExpr T (rows.get j).1 (start i)=(rows.get j).2 := by
    obtain ⟨r,hr,he⟩ := h i
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
    exact ⟨j,by simpa only [hj] using he⟩
  choose f hf using exists_col
  have hj : Function.Injective f := by
    intro i j eq
    apply hinj
    apply determine_third_displacement T anti (hgap _ (List.get_mem rows (f i)))
    have heq := hf j
    rw [← eq] at heq
    exact (hf i).trans heq.symm
  exact (Nat.not_le_of_gt hlen) (by simpa using Fintype.card_le_of_injective f hj)

#print axioms affine_square_neq_fixed
#print axioms avoid_list_by_third
end OrderTwoSlit.General

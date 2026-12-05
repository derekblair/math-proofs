import LaurentThirdImage
import CubicZeroAnyImage
import Mathlib.Tactic.FinCases

namespace OrderTwoSlit.General
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

theorem avoid_rows_with_key {K : Type*} (key : F → K) {n : Nat}
    (rows : List (Nat × F)) (hlen : rows.length < n)
    (hkey : ∀ row ∈ rows, ∀ x y, gapExpr T row.1 x=gapExpr T row.1 y → key x=key y)
    (start : Fin n → F) (hinj : Function.Injective (fun i => key (start i))) :
    ∃ i, ∀ row ∈ rows, gapExpr T row.1 (start i) ≠ row.2 := by
  classical
  by_contra h
  push_neg at h
  have exists_col (i : Fin n) : ∃ j : Fin rows.length,
      gapExpr T (rows.get j).1 (start i)=(rows.get j).2 := by
    obtain ⟨r,hr,he⟩ := h i
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hr
    exact ⟨j,by simpa only [hj] using he⟩
  choose f hf using exists_col
  have hj : Function.Injective f := by
    intro i j eq
    apply hinj
    apply hkey _ (List.get_mem rows (f i))
    have heq := hf j
    rw [← eq] at heq
    exact (hf i).trans heq.symm
  exact (Nat.not_le_of_gt hlen) (by simpa using Fintype.card_le_of_injective f hj)

theorem two_valued_gap_determines_first (anti : antiFree T) {g : Nat}
    (hg : g=1 ∨ g=2) {x y : F} (h : gapExpr T g x=gapExpr T g y) :
    difference T x=difference T y := by
  rcases hg with rfl | rfl
  · exact h
  · exact gap_two_determines T anti (by simpa [gapExpr] using h)

theorem three_starts_third (w : F) (hn : gapExpr T 3 w≠0)
    (half : Function.Injective (fun x : F => x+x)) :
    ∃ start : Fin 3 → F, Function.Injective (fun i => gapExpr T 3 (start i)) := by
  let j := gapExpr T 3 w
  have hh : j ≠ -j := by
    intro e
    apply hn
    apply half
    change j+j=0+0
    exact (congrArg (j+·) e).trans (by simp)
  let start : Fin 3 → F := fun i => [0,w,-w][i]
  let value : Fin 3 → F := fun i => [0,j,-j][i]
  have hv (i : Fin 3) : gapExpr T 3 (start i)=value i := by
    fin_cases i <;> simp [start,value,j,gapExpr,map_neg]
    all_goals abel
  refine ⟨start,?_⟩
  intro i k h
  change gapExpr T 3 (start i)=gapExpr T 3 (start k) at h
  rw [hv,hv] at h
  change j≠0 at hn
  fin_cases i <;> fin_cases k <;> simp [value,hn,Ne.symm hn,hh,Ne.symm hh] at *

theorem first_five_of_nonzero_third (anti : antiFree T) (w : F)
    (hN : difference T w ≠ 0) (hM : gapExpr T 3 w ≠ 0)
    (half : Function.Injective (fun x : F => x+x)) :
    ∃ start : Fin 5 → F, Function.Injective (fun i => difference T (start i)) := by
  classical
  let j := difference T w
  by_cases small : ∀ x, difference T x=0 ∨ difference T x=j ∨ difference T x= -j
  · exfalso
    have comm : difference T (T w)=T j := by simp [difference,j,map_sub]
    have fix : T j=j := by
      rcases small (T w) with h | h | h
      · have e : T j=T 0 := comm.symm.trans (h.trans (map_zero T).symm)
        exact False.elim (hN (T.injective e))
      · exact comm.symm.trans h
      · exact False.elim (anti_ne_of_antifree T anti hN (comm.symm.trans h))
    have hj2 : j+j= -j := by
      have hh := small (w+w)
      have eq : difference T (w+w)=j+j := by simp [difference,j,map_add]; abel
      rw [eq] at hh
      rcases hh with h | h | h
      · exact False.elim (hN (half (by simpa using h)))
      · exact False.elim (hN (add_left_cancel (h.trans (add_zero j).symm)))
      · exact h
    have hm : gapExpr T 3 w=T (T j)+T j+j := by simp [gapExpr,j,difference,map_sub] <;> abel
    exact hM (by rw [hm]; simp only [fix]; rw [hj2,neg_add_cancel])
  · push_neg at small
    obtain ⟨x,hx0,hx1,hx2⟩ := small
    exact SmallCubicModels.five_from_other T x w half hN hx0 hx1 hx2

theorem two_first_in_any_third_fiber (w base : F)
    (small : ∀ x, gapExpr T 3 x=0 ∨ gapExpr T 3 x=gapExpr T 3 w ∨
         gapExpr T 3 x= -gapExpr T 3 w)
    (start : Fin 5 → F) (hinj : Function.Injective (fun i => difference T (start i))) :
    ∃ rep : Fin 2 → F, Function.Injective (fun i => difference T (rep i)) ∧
      (∀ i, gapExpr T 3 (rep i)=gapExpr T 3 base) := by
  classical
  let r : Fin 3 → F := fun i => [0,gapExpr T 3 w,-gapExpr T 3 w][i]
  have rep (i : Fin 5) : ∃ j : Fin 3, r j=gapExpr T 3 (start i) := by
    rcases small (start i) with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  choose f hf using rep
  have hn : ¬ Function.Injective f := by
    intro h
    have hbad : 5 ≤ 3 := by simpa using Fintype.card_le_of_injective f h
    omega
  simp only [Function.Injective] at hn
  push_neg at hn
  obtain ⟨i,k,eq,ne⟩ := hn
  have mEq : gapExpr T 3 (start i)=gapExpr T 3 (start k) := (hf i).symm.trans (eq ▸ hf k)
  let y := base + (start i-start k)
  have mSame : gapExpr T 3 y=gapExpr T 3 base := by
    change thirdHom T y=thirdHom T base
    change thirdHom T (start i)=thirdHom T (start k) at mEq
    rw [show y=base+(start i-start k) from rfl,map_add,map_sub,mEq,sub_self,add_zero]
  have nNe : difference T y≠difference T base := by
    intro h
    change differenceHom T y=differenceHom T base at h
    rw [show y=base+(start i-start k) from rfl,map_add,map_sub] at h
    exact ne (hinj (sub_eq_zero.mp (add_left_cancel (h.trans (add_zero _).symm))))
  let rr : Fin 2 → F := fun i => [base,y][i]
  refine ⟨rr,?_,?_⟩
  · intro i k h
    fin_cases i <;> fin_cases k <;>
      simp [rr,nNe,Ne.symm nNe] at *
  · intro i
    fin_cases i <;> simp [rr,mSame]

#print axioms avoid_rows_with_key
#print axioms first_five_of_nonzero_third
#print axioms two_first_in_any_third_fiber
end OrderTwoSlit.General

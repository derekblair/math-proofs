import PSDPartition
open scoped BigOperators
open Finset
namespace StencilPSD

noncomputable def fiberWeight {A D : Type*} [Fintype A] [DecidableEq D]
    (g : A → D) (q : A → ℝ) (d : D) : ℝ :=
  ∑ a : A, if g a=d then q a else 0

theorem tensor_fiber {A D : Type*} [Fintype A] [DecidableEq D]
    (g : A → D) (q : A → ℝ) (m : ℕ) (d : Fin m → D) :
    (∑ x : Fin m → A, if (∀ i,g (x i)=d i) then (∏ i,q (x i)) else 0) =
      ∏ i,fiberWeight g q (d i) := by
  classical
  unfold fiberWeight
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : ∀ i,g (x i)=d i
  · rw [ite_eq_left h]
    apply prod_congr rfl
    intro i _
    rw [ite_eq_left (h i)]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi⟩:=h
    symm
    apply prod_eq_zero (mem_univ i)
    exact ite_eq_right hi

theorem tensor_filter {A D : Type*} [Fintype A] [Fintype D] [DecidableEq D]
    (g : A → D) (q : A → ℝ) (m : ℕ) (P : (Fin m → D) → Prop) [DecidablePred P] :
    (∑ x : Fin m → A, if P (fun i=>g (x i)) then (∏ i,q (x i)) else 0) =
      ∑ d : Fin m → D, if P d then (∏ i,fiberWeight g q (d i)) else 0 := by
  classical
  let G : (Fin m → A) → (Fin m → D) := fun x i=>g (x i)
  rw [←sum_fiberwise (univ : Finset (Fin m → A)) G]
  apply sum_congr rfl
  intro d _
  have he (x : Fin m → A) (hx : x ∈ univ.filter (fun x=>G x=d)) :
      G x=d := (mem_filter.mp hx).2
  by_cases h : P d
  · rw [ite_eq_left h,←tensor_fiber g q m d]
    calc
      _ = ∑ x ∈ univ.filter (fun x=>G x=d), ∏ i,q (x i) := by
        apply sum_congr rfl
        intro x hx
        change (if P (G x) then (∏ i,q (x i)) else 0) = ∏ i,q (x i)
        rw [he x hx,ite_eq_left h]
      _ = ∑ x : Fin m→A, if G x=d then (∏ i,q (x i)) else 0 := by rw [sum_filter]
      _ = _ := by
        apply sum_congr rfl
        intro x _
        simp only [G,funext_iff]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro x hx
    change (if P (G x) then (∏ i,q (x i)) else 0)=0
    rw [he x hx,ite_eq_right h]

end StencilPSD
#print axioms StencilPSD.tensor_fiber
#print axioms StencilPSD.tensor_filter

import Mathlib

namespace FiniteCountingProducts
open Matrix
open scoped BigOperators Matrix

variable {Q R A : Type*} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]

abbrev Counts (S : Type*) := Matrix S S ℕ

def word (M : A → Counts Q) (w : List A) : Counts Q := (w.map M).prod

@[simp] theorem word_nil (M : A → Counts Q) : word M []=1 := rfl
@[simp] theorem word_cons (M : A → Counts Q) (a : A) (w : List A) :
    word M (a::w)=M a*word M w := rfl

theorem word_append (M : A → Counts Q) (u v : List A) :
    word M (u++v)=word M u*word M v := by simp [word]

def product (M : Counts Q) (N : Counts R) : Counts (Q×R) :=
  fun s t => M s.1 t.1 * N s.2 t.2

omit [Fintype Q] [Fintype R] in
@[simp] theorem product_one : product (1:Counts Q) (1:Counts R)=1 := by
  ext ⟨s,u⟩ ⟨t,v⟩
  by_cases h : s=t <;> by_cases k : u=v <;> simp [product,Matrix.one_apply,h,k]

omit [DecidableEq Q] [DecidableEq R] in
theorem product_mul (M M' : Counts Q) (N N' : Counts R) :
    product M N * product M' N' = product (M*M') (N*N') := by
  ext ⟨s,u⟩ ⟨t,v⟩
  simp only [Matrix.mul_apply,product,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ac_rfl)

theorem product_word (M : A → Counts Q) (N : A → Counts R) (w : List A) :
    word (fun a => product (M a) (N a)) w=product (word M w) (word N w) := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih,product_mul]

def total (M : Counts Q) (I F : Finset Q) : ℕ :=
  ∑ i ∈ I, ∑ f ∈ F, M i f

omit [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] in
theorem total_product (M : Counts Q) (N : Counts R)
    (I F : Finset Q) (J G : Finset R) :
    total (product M N) (I.product J) (F.product G) = total M I F * total N J G := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ f ∈ F.product G, M i f.1 * N j f.2 :=
      Finset.sum_product I J (fun p => ∑ f ∈ F.product G, M p.1 f.1 * N p.2 f.2)
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ f ∈ F, ∑ g ∈ G, M i f * N j g := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      exact Finset.sum_product F G (fun p => M i p.1 * N j p.2)
    _ = _ := by
      unfold total
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]

omit [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] in
theorem ordinary_product {M : Counts Q} {N : Counts R}
    (hM : ∀ s t, M s t ≤ 1) (hN : ∀ s t, N s t ≤ 1) :
    ∀ s t, product M N s t≤1 := by
  intro s t
  exact le_trans (Nat.mul_le_mul (hM _ _) (hN _ _)) (by decide)

#print axioms product_word
#print axioms total_product
end FiniteCountingProducts

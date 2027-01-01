import MathProofs.HasseJump.SlotExtract

/-! # The two endpoint functionals of a grid

Apply the existing functional to a product vanishing at every other node.
For the leading coefficient this gives one. For the constant coefficient
it gives the product at zero. No coefficient arrays are needed.
-/
namespace HasseJump.Clique.Slots.Grid
open Finset

def others (d i : ℕ) (f : ℕ → ℚ) := ∏ j ∈ (range (d+1)).erase i, f j

def delta (x : ℕ → ℚ) (d i : ℕ) := others d i fun j => x i - x j

def endpoint (d : ℕ) (top : Bool) := pick (bif top then d else 0)

def multiplier (x : ℕ → ℚ) (d i : ℕ) (top : Bool) :=
  bif top then (1 : ℚ) else others d i (fun j => -x j)

private def test (x : ℕ → ℚ) (s : Finset ℕ) (k i : ℕ) :=
  x i ^ k * ∏ j ∈ s, (x i - x j)

private theorem step (x : ℕ → ℚ) (d : ℕ) (w : ℕ → ℚ) (s : Finset ℕ)
    (a k : ℕ) (ha : a ∉ s) :
    applyGrid x d w (test x (insert a s) k) =
      applyGrid x d w (test x s (k+1)) - x a * applyGrid x d w (test x s k) := by
  unfold applyGrid
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [test,prod_insert ha,pow_succ]
  ring

private theorem endpoints {x : ℕ → ℚ} (inj : Function.Injective x) (d : ℕ)
    (s : Finset ℕ) (k : ℕ) (h : k + s.card ≤ d) :
    applyGrid x d (pick d) (test x s k) = pick d (k + s.card) ∧
    applyGrid x d (pick 0) (test x s k) = pick 0 k * ∏ j ∈ s, (-x j) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [card_empty,Nat.add_zero] at h
    have unit : test x ∅ k = fun i => x i ^ k := by
      funext i
      rw [test,prod_empty,mul_one]
    rw [unit,card_empty,Nat.add_zero,prod_empty,mul_one]
    exact ⟨power inj d _ h,power inj d _ h⟩
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at h ⊢
    obtain ⟨l,c⟩ := ih k (by omega)
    obtain ⟨l',c'⟩ := ih (k+1) (by omega)
    have low : pick d (k+s.card) = 0 := ite_eq_right (show k+s.card ≠ d by omega)
    have high : pick 0 (k+1) = 0 := ite_eq_right (Nat.succ_ne_zero k)
    rw [step x d (pick d) s a k ha,step x d (pick 0) s a k ha,l,l',c,c',low,high,
      prod_insert ha,show k+1+s.card = k+(s.card+1) by omega]
    constructor <;> ring

/-- The signed difference product clears the denominator at a single node. -/
theorem endpoint_delta {x : ℕ → ℚ} (inj : Function.Injective x) (d i : ℕ)
    (hi : i ∈ range (d+1)) (top : Bool) :
    weights x d (endpoint d top) i * delta x d i = multiplier x d i top := by
  let s := (range (d+1)).erase i
  have size : s.card = d := by
    unfold s
    rw [card_erase_of_mem hi,card_range,Nat.add_sub_cancel]
  have isolate (w : ℕ → ℚ) :
      applyGrid x d w (test x s 0) = weights x d w i * delta x d i := by
    rw [applyGrid,sum_eq_single_of_mem i hi]
    · simp only [test,pow_zero,one_mul,delta,others,s]
    · intro j hj ne
      have m : j ∈ s := mem_erase.mpr ⟨ne,hj⟩
      have vanish : (∏ a ∈ s, (x j - x a)) = 0 := prod_eq_zero m (sub_self _)
      rw [test,vanish,mul_zero,mul_zero]
  obtain ⟨lead,constant⟩ := endpoints inj d s 0 (by omega)
  rw [← isolate]
  cases top with
  | false =>
    change applyGrid x d (pick 0) (test x s 0) = ∏ j ∈ s, (-x j)
    rw [constant,show pick 0 0 = 1 from ite_eq_left rfl,one_mul]
  | true =>
    change applyGrid x d (pick d) (test x s 0) = 1
    rw [lead,size,Nat.zero_add]
    exact ite_eq_left rfl

end HasseJump.Clique.Slots.Grid

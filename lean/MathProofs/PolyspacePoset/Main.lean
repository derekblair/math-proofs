import MathProofs.PolyspacePoset.Rate
import MathProofs.PolyspacePoset.Stack

/-! Correctness, the total subset-candidate bound and a bit bound for
completed vector entries. These are mathematical costs, without a machine
model for evaluating the primitive operations or allocating the stack. -/

namespace PolyspacePoset

open Finset

variable {α : Type*} [DecidableEq α] [PartialOrder α]
variable {P I Q A : Finset α} {xs : List α} {k d : ℕ}

theorem row_le (Q A : Finset α) (k : ℕ) :
    countRow Q A k ≤ 2^(Q ∪ A).card * (Q ∪ A).card.factorial := by
  classical
  unfold countRow words
  apply (card_filter_le _ _).trans
  apply card_biUnion_le.trans
  have le := sum_le_card_nsmul (Q ∪ A).powerset
    (fun S => (arrangements S).card) (Q ∪ A).card.factorial
    (fun S hs => by rw [card_arrangements]; exact Nat.factorial_le (card_le_card (mem_powerset.mp hs)))
  simpa only [card_powerset,nsmul_eq_mul,Nat.cast_id] using le

private theorem count_bits (n : ℕ) :
    2^n * n.factorial < 2^(n+n*n+1) := by
  have le := Nat.factorial_le_pow n
  have aux := le.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  rw [← pow_mul] at aux
  apply lt_of_le_of_lt (Nat.mul_le_mul_left (2^n) aux)
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

variable [DecidableLT α]

theorem entry_bits (hn : xs.Nodup) (hq : Q ⊆ xs.toFinset) (f : Family Q A) (k : ℕ) :
    let n := (Q ∪ A).card
    entry (counter Q A xs) k < 2^(n+n*n+1) := by
  intro n
  rw [counter_correct hn hq f]
  exact (row_le Q A k).trans_lt (count_bits n)

def topWork (xs : List α) (I : Finset α) : ℕ :=
  work xs (core I).card (core I) (maxima I)

/-- Charge the outer scan and both inner traversals for each successful split. -/
def totalWork (labels : List α) : ℕ :=
  let P := labels.toFinset
  let xs := labels.dedup
  sweep xs P (P.card/2) (fun I n =>
    n + (topWork xs I + topWork (α := αᵒᵈ) xs (P \ I))) (2^P.card)

omit [DecidableLT α] in
theorem Ideal.complement (h : Ideal P I d) :
    Ideal (α := αᵒᵈ) P (P \ I) (P.card-d) := by
  refine ⟨sdiff_subset,?_,?_⟩
  · have e := h.balance
    rw [h.size] at e
    exact Nat.eq_sub_of_add_eq e
  · intro x hx y hy lt
    exact mem_sdiff.mpr ⟨hy,fun yi => (mem_sdiff.mp hx).2
      (h.down y yi x (mem_sdiff.mp hx).1 lt)⟩

theorem right_work (xs : List α) (P : Finset α) (d : ℕ) :
    (∑ I ∈ ideals P d, (topWork (α := αᵒᵈ) xs (P \ I) : ℚ)) ≤
      outerWork (α := αᵒᵈ) xs P (P.card-d) := by
  have sub : (ideals P d).image (fun I => P \ I) ⊆
      (ideals (α := αᵒᵈ) P (P.card-d) : Finset (Finset α)) := by
    intro J hj
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hj
    exact mem_ideals.mpr (mem_ideals.mp hi).complement
  have inj : Set.InjOn (fun I => P \ I) (ideals P d : Set (Finset α)) := by
    intro I hi J hj e
    change P \ I = P \ J at e
    rw [← Finset.sdiff_sdiff_eq_self (mem_ideals.mp hi).sub,e,
      Finset.sdiff_sdiff_eq_self (mem_ideals.mp hj).sub]
  let f := fun I : Finset α => (topWork (α := αᵒᵈ) xs I : ℚ)
  have le := sum_le_sum_of_subset_of_nonneg (f := f) sub
    (fun _ _ _ => Nat.cast_nonneg _)
  rw [sum_image inj] at le
  exact le

theorem totalWork_bound (labels : List α) :
    let n := labels.toFinset.card
    (totalWork labels : ℚ) ≤ 5 * (n+1 : ℚ)^6 * (24889/10000 : ℚ)^n := by
  let P := labels.toFinset
  let xs := labels.dedup
  intro n
  have hn : xs.Nodup := List.nodup_dedup _
  have hp : P ⊆ xs.toFinset := List.toFinset_dedup.symm.le
  let price := fun I : Finset α => topWork xs I + topWork (α := αᵒᵈ) xs (P \ I)
  have eq : totalWork labels = 2^n + ∑ I ∈ ideals P (P.card/2), price I :=
    sweep_sum hn hp (fun I s => s + price I) id price (fun _ _ _ => rfl) (2^n)
  have left := outer_bound hn hp (d := P.card/2) (by omega)
  have right := (right_work xs P (P.card/2)).trans
    (outer_bound (α := αᵒᵈ) (P := P) (xs := xs) hn hp (by change 2*(P.card-P.card/2) ≤ P.card+1; omega))
  have first : (2:ℚ)^n ≤ overhead n * rate^n :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num [rate] : (2:ℚ) ≤ rate) n).trans
      (le_mul_of_one_le_left (by unfold rate; positivity) (one_le_pow₀ (by simp)))
  rw [eq, Nat.cast_add,Nat.cast_sum]
  simp only [price,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,sum_add_distrib]
  apply le_trans (add_le_add first (add_le_add left right))
  change overhead n * rate^n + (overhead n * (2 * rate^n) + overhead n * (2 * rate^n))
    ≤ 5 * overhead n * rate^n
  exact le_of_eq (by ring)

/-- The base counter counts all labelled linear extensions exactly once.
The second conjunct measures subset visits, including rejected candidates. -/
theorem base_counter (labels : List α) :
    let n := labels.toFinset.card
    exactCount labels = (extensions labels.toFinset).card ∧
    (totalWork labels : ℚ) ≤ 5 * (n+1 : ℚ)^6 * (24889/10000 : ℚ)^n :=
  ⟨exactCount_correct labels, totalWork_bound labels⟩

end PolyspacePoset

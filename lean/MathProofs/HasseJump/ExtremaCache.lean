import MathProofs.HasseJump.ExtremaFork

/-! # Finite tables for all cardinalities, including zero coefficients -/
namespace HasseJump.Extrema
open Finset Sheets SignedBags URMTreewidth
open scoped Classical
noncomputable section

abbrev Key (K : Type) := View K × ℕ
abbrev Rows (K : Type) := List (Key K × ℤ)

variable {K V : Type} [DecidableEq K]

def views (X : Finset (Pin K)) : Finset (View K) :=
  ((univ : Finset (WeakOrder X)) ×ˢ X.powerset).image fun p =>
    (rank p.1,fun i => i ∈ p.2)

def keys (X : Finset (Pin K)) (n : ℕ) := views X ×ˢ range (n+1)
def test (r : Key K) : Test K := fun s j => if (s,j) = r then 1 else 0
def record (X : Finset (Pin K)) (n : ℕ) (P : Measure K) : Rows K :=
  (keys X n).toList.map fun r => (r,P (test r))
def read (data : Rows K) : Measure K :=
  fun k => (data.map fun r => r.2 * k r.1.1 r.1.2).sum

theorem view_mem (X : Finset (Pin K)) (u : Pin K → ℕ) (P : Pin K → Prop) :
    norm X u P ∈ views X := by
  refine mem_image.mpr ⟨(compress X u,X.filter P),
    mem_product.mpr ⟨mem_univ _,mem_powerset.mpr (filter_subset _ _)⟩,?_⟩
  exact Prod.ext rfl (funext fun _ => propext mem_filter)

theorem row_bound (X : Finset (Pin K)) (n : ℕ) (P : Measure K) :
    (record X n P).length ≤ (X.card+1)^X.card * 2^X.card * (n+1) := by
  rw [record,List.length_map,length_toList,keys,card_product,card_range]
  apply Nat.mul_le_mul_right
  unfold views
  apply card_image_le.trans
  rw [card_product,card_powerset,card_univ]
  exact Nat.mul_le_mul_right _ (order_bound X)

theorem read_record (X : Finset (Pin K)) (n : ℕ) (P : Measure K) (k : Test K) :
    read (record X n P) k = ∑ r ∈ keys X n, P (test r) * k r.1 r.2 := by
  simp only [read,record,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (nodup_toList (keys X n)),toList_toFinset]

variable [Nonempty V] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem expand_entry (A : Finset V) (c : V → K) (E : Arcs V) (f : V → ℕ) (k : Test K) :
    (∑ r ∈ keys (pins A c) (Fintype.card V), entry A c E f (test r) * k r.1 r.2) =
      entry A c E f k := by
  by_cases h : Good E f
  · let r := (view A c (tied E f) f,cardRel (tied E f))
    have m : r ∈ keys (pins A c) (Fintype.card V) := by
      refine mem_product.mpr ⟨view_mem _ _ _,mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
      change cardRel (tied E f) ≤ _
      rw [cardRel_eq_card_tailsOf _ h.2.1]
      exact card_le_univ _
    rw [sum_eq_single_of_mem r m]
    · simp [entry,h,test,r]
    · intro a _ ne
      have e : (view A c (tied E f) f,cardRel (tied E f)) ≠ a := Ne.symm ne
      simp [entry,h,test,e]
  · simp [entry,h]

theorem read_total (A : Finset V) (c : V → K) (E : Arcs V) :
    read (record (pins A c) (Fintype.card V) (total A c E)) = total A c E := by
  funext k
  rw [read_record]
  unfold total integral
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← expand_entry A c E (rank a) k,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem magnitude (A : Finset V) (c : V → K) (E : Arcs V) (r : Key K) :
    |total A c E (test r)| ≤ ((A.card : ℤ)+1)^A.card := by
  have small (a : WeakOrder A) : |charge a * entry A c E (rank a) (test r)| ≤ 1 := by
    unfold entry
    split
    · unfold test
      split
      · simp only [mul_one,charge,polarity,abs_mul,abs_pow,abs_neg,abs_one,one_pow,le_refl]
      · simp
    · simp
  unfold total integral
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => small a).trans ?_)
  simpa using (show (Fintype.card (WeakOrder A) : ℤ) ≤ ((A.card : ℤ)+1)^A.card by
    exact_mod_cast order_bound A)

end
end HasseJump.Extrema

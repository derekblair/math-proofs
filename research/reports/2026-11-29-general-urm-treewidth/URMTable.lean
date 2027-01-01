import URMRows

namespace URMForestLift.Reduction.Summary.Bits
open Finset
variable {b n m : ℕ} {I : Type}
  (pool : Finset I) (row : I → Numbered b n m) (w sign : I → ℤ)

noncomputable def label (x : Numbered b n m) :=
  x.read.key (Equiv.refl _) (Equiv.refl _)

def bucket (x : Numbered b n m) := pool.filter fun i => sameKey (row i) x

def optimum (x : Numbered b n m) : WithBot ℤ :=
  (bucket pool row x).sup fun i => (w i : WithBot ℤ)

def coefficient (x : Numbered b n m) : ℤ :=
  ∑ i ∈ bucket pool row x, if (w i : WithBot ℤ) = optimum pool row w x then sign i else 0

theorem bucket_mem (x : Numbered b n m) (i : I) :
    i ∈ bucket pool row x ↔ i ∈ pool ∧ label (row i) = label x := by
  simp only [bucket,mem_filter,sameKey_iff,label]

theorem threshold (x : Numbered b n m) (k : ℤ) :
    (k : WithBot ℤ) ≤ optimum pool row w x ↔
      ∃ i ∈ pool, label (row i) = label x ∧ k ≤ w i := by
  unfold optimum
  rw [Finset.le_sup_iff (WithBot.bot_lt_coe k)]
  simp [bucket_mem,and_assoc]

theorem attained (x : Numbered b n m) (k : ℤ)
    (h : optimum pool row w x = k) :
    ∃ i ∈ pool, label (row i) = label x ∧ w i = k := by
  obtain ⟨i,hi,e,le⟩ := (threshold pool row w x k).mp h.ge
  have up := (threshold pool row w x (w i)).mpr ⟨i,hi,e,le_rfl⟩
  rw [h,WithBot.coe_le_coe] at up
  exact ⟨i,hi,e,le_antisymm up le⟩

theorem filtered (x : Numbered b n m) (k : ℤ)
    (h : optimum pool row w x = k) :
    coefficient pool row w sign x =
      ∑ i ∈ pool, if sameKey (row i) x ∧ w i = k then sign i else 0 := by
  unfold coefficient
  rw [h,bucket,sum_filter]
  simp [ite_and]

end URMForestLift.Reduction.Summary.Bits
#print axioms URMForestLift.Reduction.Summary.Bits.bucket_mem
#print axioms URMForestLift.Reduction.Summary.Bits.threshold
#print axioms URMForestLift.Reduction.Summary.Bits.attained
#print axioms URMForestLift.Reduction.Summary.Bits.filtered

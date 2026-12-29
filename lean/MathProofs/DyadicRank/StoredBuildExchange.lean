import MathProofs.DyadicRank.StoredBuildBody

/-! The branch decision is independent of every register value.
The equality already holds with arbitrary contents in the table. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape Tape.Formula
variable {n j p R : ℕ} {s t : Finset (Fin n)} {K : Type} [CommRing K]

theorem exchange {a b : ℕ} (u : Fin a → K) (v : Fin b → K)
    (f : Fin a → Fin j → Fin R → K) (g : Fin b → Fin j → Fin R → K) :
    (∑ d : Fin j → Fin R,
      (∑ x, u x * ∏ i, f x i (d i)) * ∑ y, v y * ∏ i, g y i (d i)) =
    ∑ x, ∑ y, u x * v y * ∏ i, ∑ k, f x i k * g y i k := by
  simp_rw [Fintype.prod_sum,prod_mul_distrib,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun d _ => by ring

theorem body_eq (v : Wire s t p j R → K) :
    value v (body s t p j R) = value v (direct s t p j R) := by
  unfold body
  split
  · rw [expand,value_collect,tuples_sum]
    simp only [direct,value,ite_true,addAll_eq,mulAll_eq]
    exact exchange (fun x => v (.inl (.inl false,vertex s x)))
      (fun y => v (.inl (.inl true,vertex t y)))
      (fun x i k => value v (src s t x i k)) (fun y i k => value v (dst s t y i k))
  · rfl

end DyadicRank.StoredBuild

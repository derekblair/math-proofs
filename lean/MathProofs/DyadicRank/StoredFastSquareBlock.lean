import MathProofs.DyadicRank.StoredFastSquareTensor

/-! Decompose the multiplication into 48 products of smaller
squares. The same child entry serves all sixteen output blocks. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset
open StoredCut (RingAt liftField)
open Rank48 (Ix splitIndex)
variable {I : Type} {q : ℕ}

abbrev Block4 (I : Type) (q m : ℕ) := Fin (4^m) → Fin (4^m) → RingAt I q

def dot4 (m : ℕ) (A B : Block4 I q m) : Block4 I q m :=
  fun i j => ∑ k, A i k * B k j

def mix4 (m : ℕ) (c : Ix → ℤ) (A : Block4 I q (m+1)) : Block4 I q m :=
  fun u v => ∑ a, liftField I q (c a) * A (splitIndex m (a.1,u)) (splitIndex m (a.2,v))

def child4 (m : ℕ) (A B : Block4 I q (m+1)) (r : ℕ) : Block4 I q m :=
  dot4 m (mix4 m (Rank48.left r) A) (mix4 m (Rank48.right r) B)

theorem split4 [Fact q.Prime] (ho : (16 : ZMod q) ≠ 0) (m : ℕ) (A B : Block4 I q (m+1))
    (i j : Fin 4) (u v : Fin (4^m)) :
    (∑ r ∈ range 48, liftField I q (weight4 q r (i,j)) * child4 m A B r u v) =
      dot4 (m+1) A B (splitIndex m (i,u)) (splitIndex m (j,v)) := by
  simp only [child4,dot4]
  rw [← (splitIndex m).sum_comp (fun k => A (splitIndex m (i,u)) k *
    B k (splitIndex m (j,v))),Fintype.sum_prod_type]
  simp only [mul_sum]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin 4)))]
  refine sum_congr rfl fun w _ => ?_
  exact contract4 ho
    (fun a => A (splitIndex m (a.1,u)) (splitIndex m (a.2,w)))
    (fun d => B (splitIndex m (d.1,w)) (splitIndex m (d.2,v))) i j

end DyadicRank.StoredFast

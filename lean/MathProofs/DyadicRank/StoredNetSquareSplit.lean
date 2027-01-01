import MathProofs.DyadicRank.StoredNetSquareLinear

/-! Evaluate the function-valued rank-48 identity on constant data.
The child index is a port in a batch of size 48. -/
noncomputable section
namespace DyadicRank.StoredNet
open Finset
open Rank48 (Ix splitIndex)
open StoredFast (weight4)
variable {q : ℕ}

abbrev Cell (X : Type) (m : ℕ) := X × Fin (4^m) × Fin (4^m)
abbrev Tile (q m : ℕ) := Fin (4^m) → Fin (4^m) → Coeff q

def blend (m : ℕ) (c : Ix → ℤ) (A : Tile q (m+1)) : Tile q m :=
  fun u v => ∑ a, algebraMap (ZMod q) (Coeff q) (c a) *
    A (splitIndex m (a.1,u)) (splitIndex m (a.2,v))

theorem square_split [Fact q.Prime] (ho : (16 : ZMod q) ≠ 0) (m : ℕ)
    (A B : Tile q (m+1)) (i j : Fin 4) (u v : Fin (4^m)) :
    (∑ r : Fin 48, algebraMap (ZMod q) (Coeff q) (weight4 q r.val (i,j)) *
      ∑ k, blend m (Rank48.left r.val) A u k * blend m (Rank48.right r.val) B k v) =
      ∑ k, A (splitIndex m (i,u)) k * B k (splitIndex m (j,v)) := by
  let a : StoredFast.Block4 Unit q (m+1) := fun x y _ => A x y
  let d : StoredFast.Block4 Unit q (m+1) := fun x y _ => B x y
  have h := StoredFast.split4 ho m a d i j u v
  rw [← Fin.sum_univ_eq_sum_range] at h
  have he := congrFun h (fun _ => 0)
  simp only [StoredFast.child4,StoredFast.dot4,StoredFast.mix4,Finset.sum_apply,Pi.mul_apply] at he
  exact he

end DyadicRank.StoredNet

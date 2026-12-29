import MathProofs.DyadicRank.StoredNetSquareLayers
import MathProofs.DyadicRank.StoredNetTable

/-! Fuse the recursive calls into one larger batch at the next
smaller side. The two enclosing tables are each emitted once. -/
noncomputable section
namespace DyadicRank.StoredNet
open Finset
open Rank48 (splitIndex)
variable {q b m : ℕ} [Fact q.Prime]

def square (X : Type) [Fintype X] [Layout X] (q : ℕ) [Fact q.Prime] (b : ℕ) :
    (m : ℕ) → Net (Sides X m) (Cell X m)
  | 0 => table (scalarMix X)
  | m+1 => ((table (preMix X b q m)).seq (square (Branch X) q b m)).seq
      (table (postMix X b q m))

set_option maxHeartbeats 1200000 in
theorem square_step (X : Type) [Fintype X] [Layout X] (hq : q ≤ 2^b)
    (ho : (16 : ZMod q) ≠ 0) (a : Net (Sides (Branch X) m) (Cell (Branch X) m))
    (ha : ∀ (w : Sides (Branch X) m → Coeff q) (z : Branch X) (u v : Fin (4^m)),
      a.eval w (z,u,v) = ∑ k, w (.inl (z,u,k)) * w (.inr (z,k,v)))
    (w : Sides X (m+1) → Coeff q) (x : X) (i j : Fin (4^(m+1))) :
    (((table (preMix X b q m)).seq a).seq (table (postMix X b q m))).eval w (x,i,j) =
      ∑ k, w (.inl (x,i,k)) * w (.inr (x,k,j)) := by
  obtain ⟨⟨s,u⟩,rfl⟩ := (splitIndex m).surjective i
  obtain ⟨⟨t,v⟩,rfl⟩ := (splitIndex m).surjective j
  rw [Net.seq_eval,Net.seq_eval,table_eval]
  simp only [postMix,Equiv.symm_apply_apply]
  rw [mixture_eq hq]
  simp only [ha,table_eval,preMix,Sum.elim_inl,Sum.elim_inr,mixPort,mixture_eq hq]
  exact square_split ho m (fun l r => w (.inl (x,l,r))) (fun l r => w (.inr (x,l,r))) s t u v

theorem square_eval (X : Type) [Fintype X] [Layout X] (hq : q ≤ 2^b)
    (ho : (16 : ZMod q) ≠ 0) (m : ℕ) :
    ∀ (w : Sides X m → Coeff q) (x : X) (i j : Fin (4^m)),
      (square X q b m).eval w (x,i,j) = ∑ k, w (.inl (x,i,k)) * w (.inr (x,k,j)) := by
  induction m generalizing X with
  | zero =>
    intro w x i j
    have he (k : Fin (4^0)) : k = i := by
      have hk : k.val < 1 := k.isLt
      have hi : i.val < 1 := i.isLt
      exact Fin.ext (show k.val = i.val by omega)
    rewrite [he j,square,table_eval,
      sum_eq_single_of_mem i (mem_univ _) (fun k _ h => (h (he k)).elim)]
    rfl
  | succ m ih =>
    rw [square]
    exact square_step X hq ho _ (ih (Branch X))

end DyadicRank.StoredNet

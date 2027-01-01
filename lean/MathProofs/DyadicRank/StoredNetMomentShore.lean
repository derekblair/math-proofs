import MathProofs.DyadicRank.StoredNetMomentFeatures
import MathProofs.DyadicRank.StoredNetGrid

/-! The inner dimension of this grid is exactly the number of
vertices on this shore. Both shores can use a common cost bound. -/
noncomputable section
namespace DyadicRank.StoredNet.Moment
open Tape.Formula (value)
open StoredFast (gridCost)
variable {I : Type} {p R k l m q b S : ℕ} [Fact q.Prime]

def shore (q : ℕ) [Fact q.Prime] (b : ℕ) (h : k+l = p) (hr : 1 ≤ R)
    (u : Fin m → I) (f : Fin m → Fin p → Fin R → I) :
    Net I (Fin (R^k) × Fin (R^l)) :=
  (table (ports h u f)).seq (grid q b (R^k) m (R^l) (pow_pos hr k))

theorem shore_spec (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0)
    (h : k+l = p) (hr : 1 ≤ R) (hm : m ≤ S)
    (u : Fin m → I) (f : Fin m → Fin p → Fin R → I) :
    (shore q b h hr u f).Valid (Coeff q) ∧
    (shore q b h hr u f).cost ≤
      m*(R^k+R^l)*(3*p+6) + (10*gridCost b (R^k) (R^k) S (R^l) + R^k*R^l) ∧
    ∀ (v : I → Coeff q) (i : Fin (R^k)) (j : Fin (R^l)),
      (shore q b h hr u f).eval v (i,j) =
        entry h (fun x => v (u x)) (fun x r z => v (f x r z)) i j := by
  obtain ⟨ha,hc⟩ := table_spec (Coeff q) (ports h u f) (ports_small h u f)
  obtain ⟨hb,hd,he⟩ := grid_spec (e := R^l) hq ho (pow_pos hr k) hm
  refine ⟨ha.seq hb,?_,?_⟩
  · have ht : Fintype.card (GridInput (R^k) m (R^l)) = m*(R^k+R^l) := by
      simp only [GridInput,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
      ring
    rw [ht] at hc
    exact Nat.add_le_add hc hd
  · intro v i j
    rw [shore,Net.seq_eval,he]
    simp only [table_eval,ports,value,ite_true,monomial_eval,entry,termAt]

end DyadicRank.StoredNet.Moment

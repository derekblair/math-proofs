import MathProofs.DyadicRank.StoredNetMomentShore

/-! The final scalar pairs the two table entries at the same address.
These sums have one literal zero each, including the outer sum. -/
noncomputable section
namespace DyadicRank.StoredNet.Moment
open Tape (Formula)
open Tape.Formula (value)
open StoredBuild (Small leaf_small addAll addAll_small addAll_eq)
open StoredFast (gridCost)
variable {I : Type} {p R k l m n q b : ℕ} [Fact q.Prime]

abbrev PairInput (d e : ℕ) := (Fin d × Fin e) ⊕ (Fin d × Fin e)

def dot (d e : ℕ) (_ : Unit) : Formula (PairInput d e) :=
  addAll fun i : Fin d => addAll fun j : Fin e =>
    .node true (.leaf (.inl (i,j))) (.leaf (.inr (i,j)))

theorem dot_small (d e : ℕ) (x : Unit) :
    Small (1+d*(2+e*6)) (dot d e x) := by
  rw [show 2+e*6 = 1+e*6+1 by omega,dot]
  exact addAll_small _ fun _ => addAll_small _ fun _ =>
    Small.times (leaf_small _) (leaf_small _)

def pair (q : ℕ) [Fact q.Prime] (b : ℕ) (h : k+l = p) (hr : 1 ≤ R)
    (u : Fin m → I) (v : Fin n → I)
    (f : Fin m → Fin p → Fin R → I) (g : Fin n → Fin p → Fin R → I) : Net I Unit :=
  ((shore q b h hr u f).both (shore q b h hr v g)).seq (table (dot (R^k) (R^l)))

def price (b p d e S : ℕ) :=
  S*(d+e)*(3*p+6) + 20*gridCost b d d S e + 2*d*e + (1+d*(2+e*6))

set_option maxHeartbeats 1200000 in
theorem pair_spec (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (h : k+l = p) (hr : 1 ≤ R)
    (u : Fin m → I) (v : Fin n → I)
    (f : Fin m → Fin p → Fin R → I) (g : Fin n → Fin p → Fin R → I) :
    (pair q b h hr u v f g).Valid (Coeff q) ∧
    (pair q b h hr u v f g).cost ≤ price b p (R^k) (R^l) (m+n) ∧
    ∀ w : I → Coeff q, (pair q b h hr u v f g).eval w () =
      ∑ x, ∑ y, w (u x) * w (v y) * ∏ r, ∑ z, w (f x r z) * w (g y r z) := by
  obtain ⟨ha,hc,hf⟩ := shore_spec hq ho h hr (Nat.le_add_right m n) u f
  obtain ⟨hb,hd,hg⟩ := shore_spec hq ho h hr (Nat.le_add_left n m) v g
  obtain ⟨ht,hl⟩ := table_spec (Coeff q) (dot (R^k) (R^l)) (dot_small _ _)
  refine ⟨(ha.both hb).seq ht,?_,?_⟩
  · rw [Fintype.card_unit,one_mul] at hl
    exact (Nat.add_le_add (Nat.add_le_add hc hd) hl).trans_eq (by unfold price; ring)
  · intro w
    rw [pair,Net.seq_eval,table_eval,Net.both_eval]
    simp only [dot,addAll_eq,value,ite_true,Sum.elim_inl,Sum.elim_inr,hf,hg]
    exact exchange h (fun x => w (u x)) (fun y => w (v y))
      (fun x r z => w (f x r z)) (fun y r z => w (g y r z))

end DyadicRank.StoredNet.Moment

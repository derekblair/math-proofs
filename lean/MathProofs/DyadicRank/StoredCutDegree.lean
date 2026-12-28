import MathProofs.DyadicRank.StoredCutStrip
import MathProofs.DyadicRank.Assembly

/-! Summing a weighted column over either direction of an induced
subgraph costs at most one term per incident support edge. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset
variable {I K : Type} [CommRing K] {n b h : ℕ}

def outSet (N : Fin n → List (Fin n)) (x : Fin n) := (N x).toFinset
def inSet (N : Fin n → List (Fin n)) (x : Fin n) := univ.filter fun y => x ∈ N y

def unit (b h : ℕ) := b+h+3
def price (N : Fin n → List (Fin n)) (b h : ℕ) (x : Fin n) :=
  (1+(outSet N x).card+(inSet N x).card)*unit b h

theorem in_total (N : Fin n → List (Fin n)) :
    (∑ x, (inSet N x).card) = ∑ y, (outSet N y).card := by
  have he (x : Fin n) : (inSet N x).card = ∑ y, if x ∈ N y then (1 : ℕ) else 0 := by
    rw [inSet,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
  exact congrArg Finset.card (by ext x; simp [outSet])

theorem price_total (N : Fin n → List (Fin n)) (b h : ℕ) :
    (∑ x, price N b h x) ≤ (n+2*Arena.entries N)*unit b h := by
  have he : (∑ x, (outSet N x).card) ≤ Arena.entries N :=
    sum_le_sum fun x _ => List.toFinset_card_le (N x)
  unfold price
  rw [← sum_mul,sum_add_distrib,sum_add_distrib,in_total,sum_const,card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul,mul_one]
  exact Nat.mul_le_mul_right _ (by omega)

theorem price_base (N : Fin n → List (Fin n)) (b h : ℕ) (x : Fin n) :
    b ≤ price N b h x :=
  (show b ≤ unit b h by unfold unit; omega).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem sparse_sum (N : Fin n → List (Fin n)) (x : Fin n) (s : Finset (Fin n))
    (f g : Fin n → Scalar I K) (hf : ∀ i ∈ s, Can ∅ b (f i)) (hg : ∀ i, Can ∅ h (g i))
    (hs : s.card ≤ (outSet N x).card+(inSet N x).card) :
    Can ∅ (price N b h x) (∑ i ∈ s, f i * g i) := by
  refine (total s _ (fun i hi => (hf i hi).mul (hg i))).raise ?_
  rw [price,Nat.add_assoc 1 (outSet N x).card (inSet N x).card,add_mul,one_mul]
  exact Nat.add_le_add (by unfold unit; omega) (Nat.mul_le_mul hs (by unfold unit; omega))

end DyadicRank.StoredCut

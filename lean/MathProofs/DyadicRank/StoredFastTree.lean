import MathProofs.DyadicRank.StoredFastRect
import MathProofs.DyadicRank.StoredCutLoad

/-! Use one width cap throughout. The inherited width still grows
by the outgoing rank, while the new price accounts for the two
blocked products on the two shores of each oriented rectangle. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset StoredCut
open MomentGrid (rankScale)
variable {I : Type} {n q p b k r R h : ℕ} {N : Fin n → List (Fin n)}

def treeCost (d S m P U : ℕ) :=
  2*d*m*P + (2*d*S+6*2^d)*U - 5*U

theorem treeStep (d l j m w P U : ℕ) (hu : 1 ≤ U) :
    treeCost d l m P U + treeCost d j w P U + 1 +
      ((m+w)*P+(l+j+1)*U)+1 + ((w+m)*P+(j+l+1)*U)+1 ≤
      treeCost (d+1) (l+j) (m+w) P U := by
  have he (x y : ℕ) : treeCost d x y P U + 5*U = 2*d*y*P + (2*d*x+6*2^d)*U := by
    have ht : 1 ≤ 2^d := one_le_pow₀ (by decide)
    exact Nat.sub_add_cancel ((Nat.mul_le_mul_right U (by omega :
      5 ≤ 2*d*x+6*2^d)).trans (Nat.le_add_left _ _))
  have hx := he l m
  have hy := he j w
  have heq : treeCost d l m P U + treeCost d j w P U + 1 +
      ((m+w)*P+(l+j+1)*U)+1 + ((w+m)*P+(j+l+1)*U)+1 + 5*U + 3*U =
      2*(d+1)*(m+w)*P + (2*(d+1)*(l+j)+6*2^(d+1))*U + 3 := by
    calc
      _ = (treeCost d l m P U + 5*U) + (treeCost d j w P U + 5*U) +
          2*(m+w)*P + 2*(l+j)*U + 3 := by ring
      _ = _ := by rw [hx,hy,pow_succ]; ring
  unfold treeCost at heq ⊢
  omega

theorem orientation [Fact q.Prime] {s t : Finset (Fin n)} {c : Fin n → ℕ}
    (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (hj : Disjoint s t)
    (u v : Fin n → RingAt I q) (hu : ∀ x, Can ∅ 0 (u x)) (hv : ∀ y, Can ∅ 0 (v y))
    (zs : List (Fin n → RingAt I q)) (hl : zs.length ≤ p) (hr : 1 ≤ R) (hp : 3 ≤ p)
    (h : ∀ z ∈ zs, Low s t c R (StoredCut.walk N univ z)) :
    Can ∅ (cross ((∑ x ∈ s, c x)+(∑ y ∈ t, c y)) (s.card+t.card) p R b)
      (rect (summand N u v zs) s t) := by
  obtain ⟨a,ha,hw,he⟩ := assemble zs h
  have eq : rect (summand N u v zs) s t =
      ∑ x ∈ s, ∑ y ∈ t, u x * v y * Hier.point a x y := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    have hn : x ≠ y := fun e => disjoint_left.mp hj hx (e ▸ hy)
    rw [summand,ite_eq_left hn,he x hx y hy]
  rw [eq]
  exact rectangle hq ho a u v hu hv hr hp (ha.trans_le hl) hw

def work (p R b d S m : ℕ) :=
  treeCost d S m (p*R) (rankScale R p*rate p b)

theorem work_step (d l j m w p R b : ℕ) (hr : 1 ≤ R) (hp : 3 ≤ p) :
    work p R b d l m + work p R b d j w + 1 +
      cross (m+w) (l+j) p R b+1 + cross (w+m) (j+l) p R b+1 ≤
      work p R b (d+1) (l+j) (m+w) := by
  unfold work cross
  rw [mul_assoc (l+j+1),mul_assoc (j+l+1)]
  exact treeStep _ _ _ _ _ _ _ (Nat.mul_pos (MomentGrid.scale_pos hr hp)
    (by unfold rate; omega))

end DyadicRank.StoredFast

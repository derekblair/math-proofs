import MathProofs.DyadicRank.StoredFastTile
import MathProofs.DyadicRank.StoredFastMoment
import MathProofs.DyadicRank.StoredCutRect

/-! Below the half power use the direct dot products. Above it,
compile both matrices of moments with shared blocked products. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset Hier StoredCut
open MomentGrid (rankScale)
variable {I V : Type} {q b p R S : ℕ}

def rate (p b : ℕ) := 4*p+10+2*gridRate b
def cross (m S p R b : ℕ) := m*(p*R)+(S+1)*rankScale R p*rate p b

theorem paired_bound {d e T G : ℕ} (ht : 1 ≤ T) (hs : d ≤ S) (hd : d ≤ T) (he : e ≤ T)
    (hg : G ≤ S*T*gridRate b+1) :
    S*(d+e)*(p+2)+2*G+(1+d*(2+e*2)) ≤ (S+1)*T*rate p b := by
  have ha := Nat.mul_le_mul_left S (Nat.add_le_add hd he)
  have hb : d*(2+e*2) ≤ S*(4*T) := Nat.mul_le_mul hs (by omega)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_left 2 hg))
    (Nat.add_le_add_left hb 1)).trans ?_
  unfold rate
  ring_nf
  omega

theorem priced {s t : Finset V} {c : V → ℕ} (hr : 1 ≤ R) (hp : 3 ≤ p)
    (hs : R^(p/2) ≤ s.card+t.card) :
    momentCost s t c b p R ≤ cross ((∑ x ∈ s, c x)+(∑ y ∈ t, c y)) (s.card+t.card) p R b := by
  obtain ⟨hd,he⟩ := sides hr hp
  have h := paired_bound (p := p) (MomentGrid.scale_pos hr hp) hs
    ((Nat.le_mul_of_pos_right _ hr).trans hd) he (grid_upper b hr hp hs)
  unfold momentCost cross
  dsimp only
  exact (Nat.add_le_add_left h _).trans_eq (by ring)

theorem short {s t : Finset V} {c : V → ℕ} (hr : 1 ≤ R) (hp : 3 ≤ p)
    (hs : s.card+t.card < R^(p/2)) :
    hybridCost s t c p R ≤ cross ((∑ x ∈ s, c x)+(∑ y ∈ t, c y)) (s.card+t.card) p R b := by
  have hv : volume (s.card+t.card) p R ≤ rankScale R p :=
    (min_le_right _ _).trans ((Nat.mul_le_mul_right R hs).trans (sides hr hp).1)
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.mul_le_mul_left _ hv) (Nat.le_add_right _ _))

theorem rectangle [Fact q.Prime] {s t : Finset V} {c : V → ℕ}
    (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0)
    (a : Rect V (RingAt I q)) (u v : V → RingAt I q)
    (hu : ∀ x, Can ∅ 0 (u x)) (hv : ∀ y, Can ∅ 0 (v y))
    (hr : 1 ≤ R) (hp : 3 ≤ p) (hl : a.length ≤ p)
    (hw : ∀ w ∈ a, w.length ≤ R ∧ Priced s t c w) :
    Can ∅ (cross ((∑ x ∈ s, c x)+(∑ y ∈ t, c y)) (s.card+t.card) p R b)
      (∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y) := by
  rcases lt_or_ge (s.card+t.card) (R^(p/2)) with hs | hs
  · exact (hybrid a u v hu hv hr hl hw).raise (short hr hp hs)
  · exact (moments hq ho a u v hu hv hr hl hw).raise (priced hr hp hs)

end DyadicRank.StoredFast

import MathProofs.DyadicRank.StoredFastGrid
import MathProofs.DyadicRank.StoredFastMomentStock

/-! Multiply two feature matrices along a single shore. Put the
endpoint weight into the first matrix only. The paid outputs of the
grid can be used together in the final contraction. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset
open StoredCut (Pool Can RingAt)
open scoped Classical
variable {I V X Y : Type} [Fintype X] [Fintype Y]
variable {q b d e S k l p R : ℕ} {s : Finset V} {c : V → ℕ}

theorem momentGridBound (b d : ℕ) {x y z D E S : ℕ}
    (hx : x ≤ D) (hz : z ≤ S) (hy : y ≤ E) :
    gridCost b d x z y ≤ gridCost b d D S E := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (MomentGrid.count_mono d hx)
    (MomentGrid.count_mono d hz)) (MomentGrid.count_mono d hy)
  unfold gridCost
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

set_option maxHeartbeats 600000 in
theorem momentTable [Fact q.Prime] (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0)
    (hd : 0 < d) (hx : Fintype.card X ≤ d) (hy : Fintype.card Y ≤ e)
    (hs : s.card ≤ S) (hk : k+l = p)
    (u : V → RingAt I q) (hu : ∀ x, Can ∅ 0 (u x))
    (f : V → X → RingAt I q) (g : V → Y → RingAt I q)
    (hf : Features s c k R f) (hg : Features s c l R g) :
    Bought ((∑ x ∈ s, c x)*(p*R) + s.card*(d+e)*(p+2) + gridCost b d d S e)
      (moment s u f g) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  have hleft (x : V) (h : x ∈ s) (i : X) : Can A (p+2) (u x * f x i) :=
    (((hu x).mono (empty_subset A) le_rfl).mul (ha x h i)).raise (by omega)
  have hright (x : V) (h : x ∈ s) (j : Y) : Can B (p+2) (g x j) :=
    (hb x h j).raise (by omega)
  obtain ⟨L,hL,hl⟩ := stockFeatures A s (fun x i => u x * f x i) hx hleft
  obtain ⟨M,hM,hm⟩ := stockFeatures B s g hy hright
  let U : Pool I := (A ∪ L) ∪ (B ∪ M)
  have hu' : U.card ≤ (∑ x ∈ s, c x)*(p*R) + s.card*(d+e)*(p+2) := by
    have h₁ := (card_union_le _ _).trans (Nat.add_le_add hA hL)
    have h₂ := (card_union_le _ _).trans (Nat.add_le_add hB hM)
    exact (card_union_le _ _).trans ((Nat.add_le_add h₁ h₂).trans_eq (by rw [← hk]; ring))
  obtain ⟨W,hw,he⟩ := grid hq ho U hd
    (fun (i : X) (x : ↥s) => u x * f x i) (fun (x : ↥s) (j : Y) => g x j)
    (fun i x => (hl x i).mono subset_union_left le_rfl)
    (fun x j => (hm x j).mono subset_union_right le_rfl)
  rw [Fintype.card_coe] at hw
  refine ⟨U ∪ W,(card_union_le _ _).trans
    (Nat.add_le_add hu' (hw.trans (momentGridBound b d hx hs hy))),?_⟩
  intro i j
  have eq : (∑ x : ↥s, u x * f x i * g x j) = moment s u f g i j :=
    sum_attach s (fun x => u x * f x i * g x j)
  rw [← eq]
  exact he i j

end DyadicRank.StoredFast

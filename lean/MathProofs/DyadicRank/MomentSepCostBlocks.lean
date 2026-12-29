import MathProofs.DyadicRank.MomentSepCostGlobal

/-! Count component and part labels only on the chosen ordinary
vertices. Deleted hubs and padded isolates need no part labels
in the resulting row dictionary. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset
open MomentJoint (Universal)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p d k : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Fin n → Bool} {b : Bool}

def Groups (N : Input n) (S : Finset (Fin n)) (f : Fin n → Bool) (b : Bool) (k d : ℕ) :=
  ∃ (g : Fin n → Fin n) (t : Fin n → Fin d),
    ((active S f b).image g).card ≤ k ∧
      ∀ x ∈ active S f b, ∀ y, y ∈ erase N S x ↔
        y ∈ active S f b ∧ g y = g x ∧ t y ≠ t x

theorem group_rows (hg : Groups N S f b k d) :
    (MomentTrace.rows (erase N S) (active S f b) univ).card ≤ k*d := by
  obtain ⟨g,t,hk,he⟩ := hg
  let X := active S f b
  let P := (X.image g) ×ˢ (univ : Finset (Fin d))
  let R := fun z : Fin n × Fin d => X.filter fun y => g y = z.1 ∧ t y ≠ z.2
  have hr : MomentTrace.rows (erase N S) X univ ⊆ P.image R := by
    intro Y hY
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hY
    refine mem_image.mpr ⟨(g x,t x),mem_product.mpr
      ⟨mem_image_of_mem _ hx,mem_univ _⟩,?_⟩
    ext y
    simp only [R,X,mem_filter,inter_univ,List.mem_toFinset,he x hx]
  refine ((card_le_card hr).trans card_image_le).trans ?_
  unfold P
  rw [card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right d hk

theorem grouped_units (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hh : ∀ x ∈ S, Universal N x) (hc : Closed N S f) (hg : Groups N S f b k d)
    (o : Order (Fin n)) (M : ℕ) (w : Rows n p) :
    MomentFive.units o (side N S f b) M w ≤ n+1+Arena.entries N+(k*d+2)^2*(n+1) :=
  global_units hu hn hh hc (group_rows hg) o M w

end DyadicRank.MomentSep

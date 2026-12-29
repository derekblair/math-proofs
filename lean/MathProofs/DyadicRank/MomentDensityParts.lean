import MathProofs.DyadicRank.MomentDensityRank

/-! Arbitrarily many interleaved complete multipartite components.
The grouping and the part labels occur only in the hypothesis.
Unused labels and singleton components are allowed. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Finset
open MomentIsland (Closed)
open MomentTrial (Colour)
open MomentTwin (Undirected)
open Route (Input)
variable {n d : ℕ} {N : Input n} {f : Colour n}

def Parts (N : Input n) (f : Colour n) (d : ℕ) :=
  ∃ (g : Fin n → Fin n) (t : Fin n → Fin (d+1)),
    ∀ x, f x = false → ∀ y, y ∈ N x ↔ g y = g x ∧ t y ≠ t x

theorem part_rows (hc : Closed N f) (hp : Parts N f d) (x : Fin n) (hx : f x = false) :
    (MomentTrace.rows N (N x).toFinset univ).card ≤ d := by
  obtain ⟨g,t,he⟩ := hp
  let A := univ.erase (t x)
  let B := fun i : Fin (d+1) => univ.filter fun z => g z = g x ∧ t z ≠ i
  have hs : MomentTrace.rows N (N x).toFinset univ ⊆ A.image B := by
    intro X hX
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hX
    have hm := List.mem_toFinset.mp hy
    obtain ⟨hg,ht⟩ := (he x hx y).mp hm
    have hf := (hc x y hm).symm.trans hx
    refine mem_image.mpr ⟨t y,mem_erase.mpr ⟨ht,mem_univ _⟩,?_⟩
    ext z
    simp only [B,mem_filter,mem_univ,true_and,mem_inter,and_true,List.mem_toFinset,he y hf,hg]
  refine ((card_le_card hs).trans card_image_le).trans_eq ?_
  unfold A
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel]

theorem multipartite (hn : ∀ x, x ∉ N x) (hu : Undirected N) (hc : Closed N f)
    (hp : Parts N f d) : Eligible N d f :=
  light hu hn hc (part_rows hc hp)

end DyadicRank.MomentDensity

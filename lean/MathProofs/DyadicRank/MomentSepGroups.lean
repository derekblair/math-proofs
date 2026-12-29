import MathProofs.DyadicRank.MomentSepSearch
import MathProofs.DyadicRank.MomentSepCostBlocks

/-! Recover a union of tripartite components after erasing the
separator. Padded isolates in the separator have empty rows. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset
open MomentTwin (Undirected)
open Route (Input)
variable {n k d : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Flag n}

theorem erased_symm (hu : Undirected N) (S : Finset (Fin n)) : Undirected (erase N S) := by
  intro x y
  simp only [MomentSep.erase,List.mem_filter,decide_eq_true_eq]
  rw [hu x y,@and_comm (x ∉ S) (y ∉ S)]

theorem group_local (hg : Groups N S f false k (d+1)) (x : Fin n) (hx : f x = false) :
    (MomentTrace.rows (erase N S) (erase N S x).toFinset univ).card ≤ d := by
  by_cases hs : x ∈ S
  · have h : erase N S x = [] := by simp [MomentSep.erase,hs]
    simp [h,MomentTrace.rows]
  have ha : x ∈ active S f false := mem_filter.mpr ⟨mem_univ _,hs,hx⟩
  obtain ⟨g,t,_,he⟩ := hg
  let A := univ.erase (t x)
  let B := fun i : Fin (d+1) => (active S f false).filter fun z => g z = g x ∧ t z ≠ i
  have ht : MomentTrace.rows (erase N S) (erase N S x).toFinset univ ⊆ A.image B := by
    intro X hX
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hX
    obtain ⟨hm,hl,hv⟩ := (he x ha y).mp (List.mem_toFinset.mp hy)
    refine mem_image.mpr ⟨t y,mem_erase.mpr ⟨hv,mem_univ _⟩,?_⟩
    rw [inter_univ]
    ext z
    simp only [B,mem_filter,List.mem_toFinset,he y hm,hl]
  refine ((card_le_card ht).trans card_image_le).trans_eq ?_
  unfold A
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel]

theorem discover (hu : Undirected N) (hn : ∀ x, x ∉ N x) (hc : Closed N S f)
    (hg : Groups N S f false k 3) (ha : MomentJoint.Above (erase N S) 2 f) :
    colour N S = f := by
  have ht : ∀ x, x ∉ erase N S x := fun x h => hn x (List.mem_filter.mp h).1
  exact recovered (MomentDensity.light (erased_symm hu S) ht
    ((closed_iff _ _ _).mp hc) (group_local (d := 2) hg)) ha

end DyadicRank.MomentSep

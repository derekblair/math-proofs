import MathProofs.PrototypeMotifs.Layout

/-! Deleting a fresh difference merges two distinct projected centres.
This bounds the union of all short differences without building a forest. -/
namespace PrototypeMotifs
open Finset
variable {V : Type} [DecidableEq V]

def delta (x y : Finset V) := (x \ y) ∪ (y \ x)

theorem delta_swap (x y : Finset V) : delta x y = delta y x := union_comm _ _

theorem delta_sub (x y z : Finset V) : delta x z ⊆ delta x y ∪ delta y z := by
  intro a
  simp only [delta,mem_union,mem_sdiff]
  by_cases h : a ∈ y <;> simp [h] <;> tauto

theorem triangle (x y z : Finset V) :
    (delta x z).card ≤ (delta x y).card + (delta y z).card :=
  (card_le_card (delta_sub x y z)).trans (card_union_le _ _)

theorem length_cut (x y : Finset V) : y.card ≤ x.card + (delta x y).card := by
  refine (card_le_card (show y ⊆ x ∪ delta x y from ?_)).trans (card_union_le _ _)
  intro a ha
  by_cases h : a ∈ x <;> simp [delta,h,ha]

def project (S : Finset (Finset V)) (D : Finset V) := S.image fun x => x \ D

theorem drop_card {S : Finset (Finset V)} {x y : Finset V} (a : x ∈ S) (b : y ∈ S)
    {D : Finset V} (h : ¬delta x y ⊆ D) :
    (project S (D ∪ delta x y)).card < (project S D).card := by
  let f := fun t : Finset V => t \ delta x y
  have e : project S (D ∪ delta x y) = (project S D).image f := by
    unfold project
    rw [image_image]
    apply image_congr
    intro t _
    ext z
    simp [f]; tauto
  rw [e]
  refine lt_of_le_of_ne card_image_le fun q => h ?_
  have i := card_image_iff.mp q
  have u : x \ D = y \ D := by
    apply i (mem_image_of_mem _ a) (mem_image_of_mem _ b)
    ext z
    simp only [f,mem_sdiff,delta,mem_union]
    tauto
  intro z hz
  have v : z ∈ x \ D ↔ z ∈ y \ D := by rw [u]
  simp only [delta,mem_union,mem_sdiff] at hz v
  tauto

theorem exception (S : Finset (Finset V)) (d : ℕ) (D : Finset V) :
    ∃ E : Finset V, E.card ≤ D.card + d*((project S D).card-1) ∧
      ∀ x ∈ S, ∀ y ∈ S, (delta x y).card ≤ d → delta x y ⊆ E := by
  by_cases h : ∀ x ∈ S, ∀ y ∈ S, (delta x y).card ≤ d → delta x y ⊆ D
  · exact ⟨D,Nat.le_add_right _ _,h⟩
  push Not at h
  obtain ⟨x,a,y,b,m,q⟩ := h
  have dec := drop_card a b q
  have pos : 0 < (project S (D ∪ delta x y)).card :=
    card_pos.mpr ⟨_,mem_image_of_mem _ a⟩
  obtain ⟨E,s,v⟩ := exception S d (D ∪ delta x y)
  refine ⟨E,s.trans ?_,v⟩
  have r := Nat.mul_le_mul_left d
    (show (project S (D ∪ delta x y)).card - 1 + 1 ≤ (project S D).card - 1 by omega)
  rw [Nat.mul_add,Nat.mul_one] at r
  have := card_union_le D (delta x y)
  omega
termination_by (project S D).card

end PrototypeMotifs

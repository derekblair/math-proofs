import MathProofs.DyadicRank.MomentObstructionRoot

/-! Match the halves of an arbitrary even order. Across the root,
each column on either side occurs as a singleton report. -/
noncomputable section
namespace DyadicRank.MomentObstruction
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {s t : Finset V}

structure Paired (f : V → V) (s t : Finset V) : Prop where
  turn : Function.Involutive f
  apart : ∀ x, f x ≠ x
  across : ∀ x ∈ s, f x ∈ t
  back : ∀ x ∈ t, f x ∈ s

theorem partners (hu : s ∪ t = univ) (hd : Disjoint s t) (he : s.card = t.card) :
    ∃ f : V → V, Paired f s t := by
  let e : ↥s ≃ ↥t := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,he])
  have hr (x : V) (hx : x ∉ s) : x ∈ t :=
    (mem_union.mp (show x ∈ s ∪ t by rw [hu]; exact mem_univ x)).resolve_left hx
  let f (x : V) := if h : x ∈ s then (e ⟨x,h⟩).val else (e.symm ⟨x,hr x h⟩).val
  have hl (x : V) (hx : x ∈ s) : f x = (e ⟨x,hx⟩).val := dite_eq_left hx
  have ht (x : V) (hx : x ∈ t) : f x = (e.symm ⟨x,hx⟩).val :=
    dite_eq_right (disjoint_left.mp hd.symm hx)
  have ha (x : V) (hx : x ∈ s) : f x ∈ t := by rw [hl x hx]; exact Subtype.property _
  have hb (x : V) (hx : x ∈ t) : f x ∈ s := by rw [ht x hx]; exact Subtype.property _
  refine ⟨f,?_,?_,ha,hb⟩
  · intro x
    by_cases hx : x ∈ s
    · rw [hl x hx,ht _ (e ⟨x,hx⟩).property]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
    · have h := hr x hx
      rw [ht x h,hl _ (e.symm ⟨x,h⟩).property]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩)
  · intro x h
    by_cases hx : x ∈ s
    · exact disjoint_left.mp hd hx (h ▸ ha x hx)
    · exact hx (h ▸ hb x (hr x hx))

def links (f : V → V) (x : V) := [f x]

omit [Fintype V] in
theorem singleton_row {f : V → V} {x : V} (hx : x ∈ s) (hy : f x ∈ t) :
    {f x} ∈ MomentTrace.rows (links f) s t := by
  refine mem_image.mpr ⟨x,hx,?_⟩
  rw [show (links f x).toFinset = {f x} by simp [links]]
  exact inter_eq_left.mpr (singleton_subset_iff.mpr hy)

theorem alphabet_size {f : V → V} (hu : s ∪ t = univ) (hf : Paired f s t) :
    Fintype.card V + 1 ≤ (alphabet (links f) s t).card := by
  let g (x : V) : Finset V := {x}
  have hi : Function.Injective g := by
    intro x y he
    exact mem_singleton.mp (show x ∈ g y by rw [← he]; exact mem_singleton_self x)
  have hz : ∅ ∉ univ.image g := by
    intro h
    obtain ⟨x,_,he⟩ := mem_image.mp h
    have hm : x ∈ g x := mem_singleton_self x
    rw [he] at hm
    exact notMem_empty x hm
  have hs : univ.image g ⊆ MomentTrace.rows (links f) s t ∪ MomentTrace.rows (links f) t s := by
    intro z hz'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz'
    change ({x} : Finset V) ∈ _
    have hx : x ∈ s ∪ t := by rw [hu]; exact mem_univ x
    rcases mem_union.mp hx with h | h
    · have h' := hf.across x h
      have hm := singleton_row h' (hf.back _ h')
      rw [hf.turn x] at hm
      exact mem_union_right _ hm
    · have h' := hf.back x h
      have hm := singleton_row h' (hf.across _ h')
      rw [hf.turn x] at hm
      exact mem_union_left _ hm
  calc
    _ = (insert ∅ (univ.image g)).card := by
      rw [card_insert_of_notMem hz,card_image_of_injective _ hi,card_univ]
    _ ≤ _ := card_le_card (insert_subset_insert _ hs)

end DyadicRank.MomentObstruction

import StripMultiActual
open Finset GraphClassRows Classical
namespace WindowStructure
variable {n:ℕ}
def recolourAllowed (A:Fin n→Fin n→Bool) (W R X B:Finset (Fin n))
    (Q:Fin n→Fin n→Prop) (v u:Fin n):Prop :=
    v≠u ∧ ¬Q v u ∧
      ((v∈R ∧ u∈R) ∨ (v∈X ∧ u∈X) ∨
        (((v∈B ∧ u∉B) ∨ (u∈B ∧ v∉B)) ∧ stripNear A W v u))

theorem recolour_weight_eq {A:Fin n→Fin n→Bool} {W R X B:Finset (Fin n)}
    {Q:Fin n→Fin n→Prop} {v:Fin n}
    (_hv:v∈W) (hB:B⊆W) (hXB:X⊆B) (hRB:Disjoint R B) :
    let N:=nearOpposite A W (if v∈B then W\B else B) v
    let own:=W.filter (fun u=>v≠u ∧ ¬Q v u ∧ ((v∈R ∧ u∈R) ∨ (v∈X ∧ u∈X)))
    ((N.card:ℤ)-(W.filter (recolourAllowed A W R X B Q v)).card) =
      ((N.filter (Q v)).card:ℤ)-own.card := by
  classical
  dsimp only
  let N:=nearOpposite A W (if v∈B then W\B else B) v
  let own:=W.filter (fun u=>v≠u ∧ ¬Q v u ∧ ((v∈R ∧ u∈R) ∨ (v∈X ∧ u∈X)))
  let neg:=N.filter (fun u=>¬Q v u)
  have hR : ∀ u∈R,u∉B := fun u hu=>fun hb=>Finset.disjoint_left.mp hRB hu hb
  have hN : ∀ u,u∈N ↔ u∈W ∧ ((v∈B ∧ u∉B) ∨ (u∈B ∧ v∉B)) ∧ stripNear A W v u := by
    intro u
    by_cases h:v∈B
    · simp [N,nearOpposite,h,mem_sdiff,and_assoc]
    · simp [N,nearOpposite,h]
      exact fun hu _=>hB hu
  have hd:Disjoint own neg := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    have hn: u∈N := (mem_filter.mp hu').1
    have hh:=(hN u).mp hn
    rcases (mem_filter.mp hu).2.2.2 with ⟨hvR,huR⟩|⟨hvX,huX⟩
    · rcases hh.2.1 with h|h
      · exact hR v hvR h.1
      · exact hR u huR h.1
    · rcases hh.2.1 with h|h
      · exact h.2 (hXB huX)
      · exact h.2 (hXB hvX)
  have he : W.filter (recolourAllowed A W R X B Q v)=own∪neg := by
    ext u
    simp only [mem_filter,mem_union,recolourAllowed,own,neg]
    rw [hN u]
    constructor
    · rintro ⟨hu,hne,hq,hmain|hmain|hcross⟩
      · exact Or.inl ⟨hu,hne,hq,Or.inl hmain⟩
      · exact Or.inl ⟨hu,hne,hq,Or.inr hmain⟩
      · exact Or.inr ⟨⟨hu,hcross⟩,hq⟩
    · rintro (⟨hu,hne,hq,hmain⟩|⟨⟨hu,hcross,hnear⟩,hq⟩)
      · exact ⟨hu,hne,hq,hmain.elim Or.inl (fun h=>Or.inr (Or.inl h))⟩
      · have hne:v≠u := by intro h; subst u; rcases hcross with h|h <;> exact h.2 h.1
        exact ⟨hu,hne,hq,Or.inr (Or.inr ⟨hcross,hnear⟩)⟩
  change (N.card:ℤ)-(W.filter (recolourAllowed A W R X B Q v)).card =
    ((N.filter (Q v)).card:ℤ)-own.card
  rw [he,card_union_of_disjoint hd]
  have hn : neg.card=N.card-(N.filter (Q v)).card := by
    dsimp [neg]; rw [filter_not,card_sdiff_of_subset (filter_subset _ _)]
  have hh:=card_le_card (filter_subset (Q v) N)
  omega
#print axioms recolour_weight_eq
end WindowStructure

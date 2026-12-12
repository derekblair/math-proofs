import Mathlib.Data.Finset.Card

open Finset
namespace EGRim

variable {V : Type*} [DecidableEq V]

/-- Exact rim port argument. Vertices outside either first branch are reached
once from that branch; an ordinary third-branch vertex has only two rim
ports. No symmetric adjacency with a huge degree at the unique third-cone
hub can meet those requirements. -/
theorem no_exceptional_rim_hub
    (A B C : Finset V) (N : V → Finset V) (h : V) (hc : h∈C)
    (AB : Disjoint A B) (AC : Disjoint A C) (BC : Disjoint B C)
    (sym : ∀ u v, u∈N v ↔ v∈N u)
    (noLoop : ∀ u, u∉N u)
    (cov : N h ⊆ A ∪ B ∪ C)
    (aCover : ∀ u∈C, ∃ a∈A, a∈N u)
    (bCover : ∀ u∈C, ∃ b∈B, b∈N u)
    (aUnique : ∀ a b, a∈A → b∈A → a∈N h → b∈N h → a=b)
    (bUnique : ∀ a b, a∈B → b∈B → a∈N h → b∈N h → a=b)
    (ordCap : ∀ u∈C, u≠h → (N u).card≤2) :
    (N h).card≤2 := by
  obtain ⟨a,ha,haN⟩ := aCover h hc
  obtain ⟨b,hb,hbN⟩ := bCover h hc
  have sub : N h ⊆ {a,b} := by
    intro u hu
    have hmem : u∈A ∨ u∈B ∨ u∈C := by
      have t := cov hu
      simp only [Finset.mem_union] at t
      tauto
    rcases hmem with ha'|hb'|hc'
    · have e := aUnique u a ha' ha hu haN
      simp [e]
    · have e := bUnique u b hb' hb hu hbN
      simp [e]
    · have hne : u≠h := fun e => noLoop h (e ▸ hu)
      have hhN : h∈N u := (sym u h).mp hu
      obtain ⟨x,hx,hxN⟩ := aCover u hc'
      obtain ⟨y,hy,hyN⟩ := bCover u hc'
      have xy : x≠y := fun e => Finset.disjoint_left.mp AB hx (e ▸ hy)
      have xh : x≠h := fun e => Finset.disjoint_left.mp AC hx (e.symm ▸ hc)
      have yh : y≠h := fun e => Finset.disjoint_left.mp BC hy (e.symm ▸ hc)
      have cap : ({x,y,h}:Finset V) ⊆ N u := by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl <;> assumption
      have card : ({x,y,h}:Finset V).card=3 := by
        simp [xy,xh,yh]
      have w := Finset.card_le_card cap
      rw [card] at w
      exact False.elim (by have p := ordCap u hc' hne; omega)
  have p := Finset.card_le_card sub
  have ab : a≠b := fun e => Finset.disjoint_left.mp AB ha (e.symm ▸ hb)
  simpa [ab] using p

#print axioms no_exceptional_rim_hub
end EGRim

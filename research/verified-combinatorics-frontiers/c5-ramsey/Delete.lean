import Packing
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

set_option maxHeartbeats 400000
open Finset
open scoped BigOperators
namespace C5Radius

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
  [DecidableRel G.Adj]

theorem split_edge_charge (A B R : Finset V)
    (cover : ∀ x, x ∈ B ∨ x ∈ A ∨ x ∈ R)
    (sep : ∀ x ∈ A, ∀ y ∈ R, ¬ G.Adj x y) :
    G.edgeFinset.card ≤ (G.induce (A : Set V)).edgeFinset.card +
                         (G.induce (R : Set V)).edgeFinset.card +
                         ∑ b ∈ B, G.degree b := by
  classical
  let a := G.edgeFinset ∩ A.sym2
  let r := G.edgeFinset ∩ R.sym2
  have cardEq (T : Finset V) : (G.edgeFinset ∩ T.sym2).card =
      (G.induce (T : Set V)).edgeFinset.card := by
    have h := SimpleGraph.map_edgeFinset_induce (G := G) (s := (T : Set V))
    simp only [Finset.toFinset_coe] at h
    let L := (G.induce (T : Set V)).edgeFinset
    have hh : L.map (Function.Embedding.subtype (· ∈ (T : Set V))).sym2Map = G.edgeFinset ∩ T.sym2 := by
      rw [← h]
      congr 1
      ext e
      simp [L, SimpleGraph.mem_edgeFinset]
    simpa [L] using (congrArg Finset.card hh).symm
  let b := B.biUnion (fun x => G.incidenceFinset x)
  have h : G.edgeFinset ⊆ (a ∪ r) ∪ b := by
    intro z hz
    induction z using Sym2.ind with
    | h x y =>
      have xy : G.Adj x y := G.mem_edgeFinset.mp hz
      have left (hx : x ∈ B) : s(x,y) ∈ b := mem_biUnion.mpr
        ⟨x,hx,(G.mem_incidenceFinset _ _).mpr (G.mk'_mem_incidenceSet_left_iff.mpr xy)⟩
      have right (hy : y ∈ B) : s(x,y) ∈ b := mem_biUnion.mpr
        ⟨y,hy,(G.mem_incidenceFinset _ _).mpr (G.mk'_mem_incidenceSet_right_iff.mpr xy)⟩
      have inA (hx : x ∈ A) (hy : y ∈ A) : s(x,y) ∈ a := by
        unfold a
        exact mem_inter.mpr ⟨hz, by simpa using ⟨hx,hy⟩⟩
      have inR (hx : x ∈ R) (hy : y ∈ R) : s(x,y) ∈ r := by
        unfold r
        exact mem_inter.mpr ⟨hz, by simpa using ⟨hx,hy⟩⟩
      apply mem_union.mpr
      rcases cover x with hx | hx | hx
      · exact Or.inr (left hx)
      · rcases cover y with hy | hy | hy
        · exact Or.inr (right hy)
        · exact Or.inl (mem_union.mpr (Or.inl (inA hx hy)))
        · exact (sep x hx y hy xy).elim
      · rcases cover y with hy | hy | hy
        · exact Or.inr (right hy)
        · exact (sep y hy x hx xy.symm).elim
        · exact Or.inl (mem_union.mpr (Or.inr (inR hx hy)))
  calc
    _ ≤ ((a ∪ r) ∪ b).card := card_le_card h
    _ ≤ (a ∪ r).card + b.card := card_union_le _ _
    _ ≤ a.card + r.card + ∑ b ∈ B, G.degree b := by
      apply add_le_add (card_union_le _ _)
      have hh : b.card ≤ ∑ x ∈ B, (G.incidenceFinset x).card := card_biUnion_le
      simpa only [G.card_incidenceFinset_eq_degree] using hh
    _ = _ := by rw [show a.card = _ from cardEq A, show r.card = _ from cardEq R]

#print axioms split_edge_charge
end C5Radius

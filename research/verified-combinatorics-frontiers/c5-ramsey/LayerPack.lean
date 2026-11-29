import Packing
namespace C5Radius
open Finset
open scoped BigOperators

variable {V : Type*} (G : SimpleGraph V)

theorem indep_map [DecidableEq V] {s : Set V} {T : Finset s}
    (ht : (G.induce s).IsIndepSet T) :
    G.IsIndepSet (↑(T.map (Function.Embedding.subtype (· ∈ s))) : Set V) := by
  intro x hx y hy ne
  obtain ⟨u,hu,eu⟩ := mem_map.mp hx
  obtain ⟨v,hv,ev⟩ := mem_map.mp hy
  subst x
  subst y
  exact ht hu hv (fun f => ne (congrArg Subtype.val f))

theorem colored_card [Finite V] [DecidableEq V] {A : Finset V} (c : V → Fin 3)
    (proper : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → c u ≠ c v) :
    A.card ≤ 3 * G.indepNum := by
  classical
  have h (i : Fin 3) : (A.filter (fun x => c x = i)).card ≤ G.indepNum := by
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    intro u hu v hv _ uv
    have a := mem_filter.mp hu
    have b := mem_filter.mp hv
    exact proper u a.1 v b.1 uv (a.2.trans b.2.symm)
  have H := sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ => h i)
  rw [sum_card_filters] at H
  simpa using H

theorem colored_induced_card [Fintype V] [DecidableEq V] {A : Finset V}
    (c : (G.induce (A : Set V)).Coloring (Fin 3)) :
    A.card ≤ 3 * (G.induce (A : Set V)).indepNum := by
  classical
  letI : Fintype ↑(A : Set V) := Fintype.ofFinite _
  have H := colored_card (G.induce (A : Set V))
    (A := (univ : Finset ↑(A : Set V))) c
    (fun u _ v _ h => c.valid h)
  simpa using H

theorem separated_indep [Finite V] [DecidableEq V] {A R : Finset V}
    (dis : Disjoint A R) (sep : ∀ u ∈ A, ∀ v ∈ R, ¬ G.Adj u v) :
    (G.induce (A : Set V)).indepNum + (G.induce (R : Set V)).indepNum ≤ G.indepNum := by
  classical
  obtain ⟨X,hx⟩ := (G.induce (A : Set V)).exists_isNIndepSet_indepNum
  obtain ⟨Y,hy⟩ := (G.induce (R : Set V)).exists_isNIndepSet_indepNum
  let X' := X.map (Function.Embedding.subtype (· ∈ (A : Set V)))
  let Y' := Y.map (Function.Embedding.subtype (· ∈ (R : Set V)))
  have xs : X' ⊆ A := fun v h => by
    obtain ⟨u,_,eu⟩ := mem_map.mp h
    exact eu ▸ u.property
  have ys : Y' ⊆ R := fun v h => by
    obtain ⟨u,_,eu⟩ := mem_map.mp h
    exact eu ▸ u.property
  have hc := union_indep (indep_map G hx.isIndepSet) (indep_map G hy.isIndepSet)
    (fun u hu v hv => sep u (xs hu) v (ys hv))
  have H := hc.card_le_indepNum
  change (X' ∪ Y').card ≤ G.indepNum at H
  rw [card_union_of_disjoint (dis.mono xs ys)] at H
  simpa [X',Y',hx.card_eq,hy.card_eq] using H

#print axioms separated_indep
#print axioms colored_induced_card
end C5Radius

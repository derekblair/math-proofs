import CycleBridge
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped BigOperators
namespace C5Radius

variable {V : Type*} {G : SimpleGraph V}

theorem union_indep {A B : Finset V} [DecidableEq V]
    (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.IsIndepSet (↑(A ∪ B) : Set V) := by
  intro x hx y hy ne
  simp only [mem_coe, mem_union] at hx hy
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact ha hx hy ne
  · exact hcross x hx y hy
  · exact fun h => hcross y hy x hx h.symm
  · exact hb hx hy ne

theorem sum_card_filters {A : Finset V} [DecidableEq V] (f : V → Fin 3) :
    (∑ i : Fin 3, (A.filter (fun x => f x = i)).card) = A.card := by
  classical
  rw [← card_eq_sum_card_fiberwise (s := A) (t := univ) (f := f)
    (fun a ha => mem_univ (f a))]

theorem pack_unique_parents [Finite V] [DecidableEq V] {A B : Finset V}
    (dis : Disjoint A B) (c : V → Fin 3) (par : V → V)
    (cprop : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → c u ≠ c v)
    (bi : G.IsIndepSet B)
    (only : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u = par v) :
    A.card + 2 * B.card ≤ 3 * G.indepNum := by
  classical
  let X (i : Fin 3) := A.filter (fun x => c x = i)
  let Y (i : Fin 3) := B.filter (fun y => c (par y) ≠ i)
  have h (i : Fin 3) : (X i).card + (Y i).card ≤ G.indepNum := by
    have hx : G.IsIndepSet (X i) := by
      intro u hu v hv _
      have a := mem_filter.mp hu
      have b := mem_filter.mp hv
      exact fun e => cprop u a.1 v b.1 e (a.2.trans b.2.symm)
    have hy : G.IsIndepSet (Y i) := by
      intro u hu v hv ne
      exact bi (mem_filter.mp hu).1 (mem_filter.mp hv).1 ne
    have cross : ∀ u ∈ X i, ∀ v ∈ Y i, ¬ G.Adj u v := by
      intro u hu v hv e
      have a := mem_filter.mp hu
      have b := mem_filter.mp hv
      exact b.2 ((only u a.1 v b.1 e) ▸ a.2)
    have dh : Disjoint (X i) (Y i) := dis.mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_union_of_disjoint dh]
    exact (union_indep hx hy cross).card_le_indepNum
  have H := sum_le_sum (s := (univ : Finset (Fin 3))) (fun i _ => h i)
  rw [sum_add_distrib] at H
  have hX : (∑ i : Fin 3, (X i).card) = A.card := sum_card_filters c
  let Z (i : Fin 3) := B.filter (fun y => c (par y) = i)
  have hZ : (∑ i : Fin 3, (Z i).card) = B.card := sum_card_filters (c ∘ par)
  have yz (i : Fin 3) : (Y i).card + (Z i).card = B.card := by
    simpa [Y,Z,add_comm] using card_filter_add_card_filter_not (s := B)
      (fun y => c (par y) = i)
  have q : (∑ i : Fin 3, ((Y i).card + (Z i).card)) = 3 * B.card := by
    simp [yz]
  rw [sum_add_distrib,hZ] at q
  rw [hX] at H
  simp at H
  omega

#print axioms pack_unique_parents
end C5Radius

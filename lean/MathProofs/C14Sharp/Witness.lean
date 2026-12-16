import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Tauto

/-! The hairy thirteen-clique from PR #190. Count the whole graph by
summing the degrees on the core and on the leaves separately. -/
namespace C14HairyThirteenWitness
open Finset
abbrev V (r : ℕ) := Fin 13 ⊕ (Fin 13 × Fin r)
def core {r : ℕ} (i : Fin 13) : V r := Sum.inl i
def leaf {r : ℕ} (i : Fin 13) (j : Fin r) : V r := Sum.inr (i,j)
def Adj {r : ℕ} : V r → V r → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr j => i = j.1
  | .inr i, .inl j => i.1 = j
  | .inr _, .inr _ => False
instance {r} (a b : V r) : Decidable (Adj a b) := by
  cases a <;> cases b <;> unfold Adj <;> infer_instance
def graph (r : ℕ) : SimpleGraph (V r) where
  Adj := Adj
  symm := ⟨by intro a b h; cases a <;> cases b <;> simp only [Adj] at * <;> tauto⟩
  loopless := ⟨by intro a; cases a <;> simp [Adj]⟩
instance (r : ℕ) : DecidableRel (graph r).Adj := fun _ _ => inferInstanceAs (Decidable (Adj _ _))

theorem degree_core (r : ℕ) (i : Fin 13) :
    (graph r).degree (Sum.inl i) = 12 + r := by
  let ce : Fin 13 ↪ V r := ⟨Sum.inl, fun _ _ e => Sum.inl.inj e⟩
  let pe : Fin r ↪ V r := ⟨leaf i, fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2⟩
  let A := ((univ : Finset (Fin 13)).erase i).map ce
  let B := (univ : Finset (Fin r)).map pe
  have eq : (graph r).neighborFinset (Sum.inl i) = A ∪ B := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, mem_union]
    constructor
    · intro h
      rcases z with j | ⟨j,v⟩
      · exact Or.inl (mem_map.mpr ⟨j,mem_erase.mpr ⟨h.symm,mem_univ _⟩,rfl⟩)
      · change i = j at h
        subst j
        exact Or.inr (mem_map.mpr ⟨v,mem_univ _,rfl⟩)
    rintro (h|h)
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact (mem_erase.mp hj).1.symm
    · obtain ⟨v,_,rfl⟩ := mem_map.mp h
      rfl
  have dis : Disjoint A B := by
    rw [disjoint_left]
    rintro z hz hw
    obtain ⟨j,_,rfl⟩ := mem_map.mp hz
    obtain ⟨v,_,e⟩ := mem_map.mp hw
    cases e
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, card_union_of_disjoint dis]
  simp [A,B]

theorem degree_leaf (r : ℕ) (z : Fin 13 × Fin r) :
    (graph r).degree (Sum.inr z) = 1 := by
  have eq : (graph r).neighborFinset (Sum.inr z) = {core z.1} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    cases y <;> simp [graph,Adj,core,eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, card_singleton]

theorem max_degree (r : ℕ) : (graph r).maxDegree = 12 + r := by
  refine le_antisymm ((graph r).maxDegree_le_of_forall_degree_le _ ?_) ?_
  · rintro (i|z)
    · exact (degree_core r i).le
    rw [degree_leaf]
    omega
  · exact (degree_core r 0).symm.le.trans ((graph r).degree_le_maxDegree _)

theorem edge_count (r : ℕ) : (graph r).edgeFinset.card = 78 + 13*r := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges (graph r)
  rw [Fintype.sum_sum_type] at h
  simp only [degree_core,degree_leaf,sum_const,card_univ,Fintype.card_fin,
    Fintype.card_prod,smul_eq_mul] at h
  omega

theorem strong (r : ℕ) : ∀ a b c d : V r, (graph r).Adj a b → (graph r).Adj c d →
    a = c ∨ a = d ∨ b = c ∨ b = d ∨
    (graph r).Adj a c ∨ (graph r).Adj a d ∨ (graph r).Adj b c ∨ (graph r).Adj b d := by
  intro a b c d h j
  cases a <;> cases b <;> cases c <;> cases d
  all_goals simp [graph,Adj] at *
  all_goals tauto

private theorem adj_next : ∀ i : Fin 14, (SimpleGraph.cycleGraph 14).Adj i (i+1) := by decide
private theorem adj_prev : ∀ i : Fin 14, (SimpleGraph.cycleGraph 14).Adj i (i-1) := by decide
private theorem ne_prev_next : ∀ i : Fin 14, i+1 ≠ i-1 := by decide

theorem c14_free (r : ℕ) :
    ¬ ∃ x : V r, ∃ p : (graph r).Walk x x, p.IsCycle ∧ p.length = 14 := by
  intro hc
  obtain ⟨⟨f,hf⟩,inj⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2<14)).mpr hc
  have is_core (i : Fin 14) : ∃ j : Fin 13, f i = core j := by
    cases hi : f i with
    | inl j => exact ⟨j,rfl⟩
    | inr p =>
      have ha := hf (adj_next i)
      have hb := hf (adj_prev i)
      rw [hi] at ha hb
      have unique (x : V r) (hx : (graph r).Adj (Sum.inr p) x) : x = core p.1 := by
        cases x with
        | inl a =>
          change p.1 = a at hx
          exact congrArg core hx.symm
        | inr a => exact hx.elim
      exact (ne_prev_next i (inj ((unique _ ha).trans (unique _ hb).symm))).elim
  choose g hg using is_core
  have gi : Function.Injective g := by
    intro a b e
    apply inj
    change f a = f b
    rw [hg,hg,e]
  have h := Fintype.card_le_of_injective g gi
  simp only [Fintype.card_fin] at h
  omega

end C14HairyThirteenWitness

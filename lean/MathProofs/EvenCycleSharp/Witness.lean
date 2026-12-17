import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Tauto

/-! The complete graph on `n` core vertices with `r` private leaves at each core
vertex. Every edge has a core endpoint, so any two edges meet or are joined by a
core edge. A leaf has one neighbour, so a cycle stays inside the core and has at
most `n` vertices. The edge count follows from the degree sum. -/
namespace EvenCycleSharp.Hairy
open Finset

abbrev V (n r : ℕ) := Fin n ⊕ (Fin n × Fin r)

/-- The core vertex `i`. -/
def core {n r : ℕ} (i : Fin n) : V n r := Sum.inl i

/-- The leaf number `j` attached to the core vertex `i`. -/
def leaf {n r : ℕ} (i : Fin n) (j : Fin r) : V n r := Sum.inr (i,j)

/-- Distinct core vertices are adjacent, and each leaf is adjacent to its own core vertex. -/
def Adj {n r : ℕ} : V n r → V n r → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr j => i = j.1
  | .inr i, .inl j => i.1 = j
  | .inr _, .inr _ => False

instance {n r : ℕ} (a b : V n r) : Decidable (Adj a b) := by
  cases a <;> cases b <;> unfold Adj <;> infer_instance

/-- The hairy complete graph. -/
def graph (n r : ℕ) : SimpleGraph (V n r) where
  Adj := Adj
  symm := ⟨by intro a b h; cases a <;> cases b <;> simp only [Adj] at * <;> tauto⟩
  loopless := ⟨by intro a; cases a <;> simp [Adj]⟩

instance (n r : ℕ) : DecidableRel (graph n r).Adj :=
  fun _ _ => inferInstanceAs (Decidable (Adj _ _))

/-- A core vertex sees the other `n - 1` core vertices and its `r` leaves. -/
theorem degree_core (n r : ℕ) (i : Fin n) :
    (graph n r).degree (Sum.inl i) = n - 1 + r := by
  let ce : Fin n ↪ V n r := ⟨Sum.inl, fun _ _ e => Sum.inl.inj e⟩
  let pe : Fin r ↪ V n r := ⟨leaf i, fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2⟩
  let A := ((univ : Finset (Fin n)).erase i).map ce
  let B := (univ : Finset (Fin r)).map pe
  have eq : (graph n r).neighborFinset (Sum.inl i) = A ∪ B := by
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

/-- A leaf sees only its core vertex. -/
theorem degree_leaf (n r : ℕ) (z : Fin n × Fin r) :
    (graph n r).degree (Sum.inr z) = 1 := by
  have eq : (graph n r).neighborFinset (Sum.inr z) = {core z.1} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    cases y <;> simp [graph,Adj,core,eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eq, card_singleton]

/-- Every degree is at most `n - 1 + r`. -/
theorem degree_le (n r : ℕ) (v : V n r) : (graph n r).degree v ≤ n - 1 + r := by
  rcases v with i | z
  · exact (degree_core n r i).le
  · rw [degree_leaf]
    have := z.2.pos
    omega

/-- Twice the number of edges is the degree sum `n (n - 1 + r) + n r`. -/
theorem two_mul_edge_count (n r : ℕ) :
    2 * (graph n r).edgeFinset.card = n * (n - 1 + r) + n * r := by
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges (graph n r)
  rw [Fintype.sum_sum_type] at h
  simp only [degree_core,degree_leaf,sum_const,card_univ,Fintype.card_fin,
    Fintype.card_prod,smul_eq_mul,mul_one] at h
  omega

/-- Any two edges share an endpoint or are joined by an edge. -/
theorem strong (n r : ℕ) : ∀ a b c d : V n r, (graph n r).Adj a b → (graph n r).Adj c d →
    a = c ∨ a = d ∨ b = c ∨ b = d ∨
    (graph n r).Adj a c ∨ (graph n r).Adj a d ∨ (graph n r).Adj b c ∨ (graph n r).Adj b d := by
  intro a b c d h j
  cases a <;> cases b <;> cases c <;> cases d
  all_goals simp [graph,Adj] at *
  all_goals tauto

/-- A cycle has more than two vertices, and each of its vertices has two
neighbours on it. A leaf has only one neighbour, so every vertex of a cycle is a
core vertex and the cycle has at most `n` vertices. -/
theorem cycle_free (n r m : ℕ) (hm : n < m) :
    ¬ ∃ x : V n r, ∃ p : (graph n r).Walk x x, p.IsCycle ∧ p.length = m := by
  rintro ⟨x,p,hp,hlen⟩
  have three : 3 ≤ m := hlen ▸ hp.three_le_length
  obtain ⟨t,rfl⟩ : ∃ t, m = t + 3 := ⟨m - 3, by omega⟩
  obtain ⟨⟨f,hf⟩,inj⟩ :=
    (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < t + 3)).mpr ⟨x,p,hp,hlen⟩
  have is_core (i : Fin (t + 3)) : ∃ j : Fin n, f i = core j := by
    cases hi : f i with
    | inl j => exact ⟨j,rfl⟩
    | inr z =>
      have unique (y : V n r) (hy : (graph n r).Adj (Sum.inr z) y) : y = core z.1 := by
        cases y with
        | inl a => exact congrArg core (show z.1 = a from hy).symm
        | inr a => exact hy.elim
      have small : ((SimpleGraph.cycleGraph (t + 3)).neighborFinset i).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb
        have ha' := hf ((SimpleGraph.cycleGraph (t + 3)).mem_neighborFinset i a |>.mp ha)
        have hb' := hf ((SimpleGraph.cycleGraph (t + 3)).mem_neighborFinset i b |>.mp hb)
        rw [hi] at ha' hb'
        exact inj ((unique _ ha').trans (unique _ hb').symm)
      rw [SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.cycleGraph_degree_three_le] at small
      omega
  choose g hg using is_core
  have gi : Function.Injective g := by
    intro a b e
    apply inj
    change f a = f b
    rw [hg,hg,e]
  have h := Fintype.card_le_of_injective g gi
  simp only [Fintype.card_fin] at h
  omega

end EvenCycleSharp.Hairy

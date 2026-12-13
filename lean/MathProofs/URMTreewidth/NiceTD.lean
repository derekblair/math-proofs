import MathProofs.URMTreewidth.Basic

/-!
# Nice Tree Decompositions with Edge Introduction

Defines a clean inductive nice tree decomposition `NiceTD V` with the five standard node
types (`leaf`, `introV`, `forgetV`, `introE`, `join`), local structural validity
`SubtreeValid G t td`, root validity `RootValid G t td`, and the top-down outside-edge
separation invariant `CtxValid G td E_out`.

Every nice tree decomposition node maintains:
- `bag`: current bag of vertices (`|bag| ≤ t + 1`),
- `allVerts`: all vertices introduced in the subtree,
- `introEdges`: all graph edges introduced in the subtree,
- `nodeCount`: total number of nodes in the decomposition tree.

The top-down invariant `CtxValid G td E_out` certifies that `E_out ⊆ G.edgeSet` is disjoint
from `td.introEdges` and every edge of `E_out` touching `td.allVerts` only touches it inside
`td.bag`, yielding the exact separator hypothesis required by `bottleneckVal_union_eq_mmJoinList`.
-/

namespace URMTreewidth

open Finset

/-- Inductive nice tree decomposition with explicit edge-introduction nodes. -/
inductive NiceTD (V : Type*) where
  | leaf : NiceTD V
  | introV (v : V) (c : NiceTD V) : NiceTD V
  | forgetV (v : V) (c : NiceTD V) : NiceTD V
  | introE (u v : V) (c : NiceTD V) : NiceTD V
  | join (a b : NiceTD V) : NiceTD V

namespace NiceTD

variable {V : Type*}

/-- Current bag of vertices at the root of a subtree. -/
def bag [DecidableEq V] : NiceTD V → Finset V
  | leaf => ∅
  | introV v c => insert v c.bag
  | forgetV v c => c.bag.erase v
  | introE _ _ c => c.bag
  | join a _ => a.bag

/-- Set of all vertices appearing in any bag of the subtree. -/
def allVerts [DecidableEq V] : NiceTD V → Finset V
  | leaf => ∅
  | introV v c => insert v c.allVerts
  | forgetV _ c => c.allVerts
  | introE _ _ c => c.allVerts
  | join a b => a.allVerts ∪ b.allVerts

/-- Set of all graph edges introduced in the subtree. -/
def introEdges [DecidableEq V] : NiceTD V → Finset (Sym2 V)
  | leaf => ∅
  | introV _ c => c.introEdges
  | forgetV _ c => c.introEdges
  | introE u v c => insert s(u, v) c.introEdges
  | join a b => a.introEdges ∪ b.introEdges

/-- Number of nodes in the decomposition tree. -/
def nodeCount : NiceTD V → ℕ
  | leaf => 1
  | introV _ c => c.nodeCount + 1
  | forgetV _ c => c.nodeCount + 1
  | introE _ _ c => c.nodeCount + 1
  | join a b => a.nodeCount + b.nodeCount + 1

theorem nodeCount_pos (td : NiceTD V) : 0 < td.nodeCount := by
  cases td <;> simp [nodeCount]

/-- Structural validity of a subtree of a nice tree decomposition of `G` of width at most `t`. -/
def SubtreeValid [DecidableEq V] (G : SimpleGraph V) (t : ℕ) : NiceTD V → Prop
  | leaf => True
  | introV v c => v ∉ c.allVerts ∧ (insert v c.bag).card ≤ t + 1 ∧ SubtreeValid G t c
  | forgetV v c => v ∈ c.bag ∧ SubtreeValid G t c
  | introE u v c =>
      G.Adj u v ∧ u ∈ c.bag ∧ v ∈ c.bag ∧ s(u, v) ∉ c.introEdges ∧ SubtreeValid G t c
  | join a b =>
      a.bag = b.bag ∧ a.allVerts ∩ b.allVerts ⊆ a.bag ∧
      Disjoint a.introEdges b.introEdges ∧ SubtreeValid G t a ∧ SubtreeValid G t b

/-- Full validity of a nice tree decomposition of `G` of width at most `t` with empty root bag
and every edge of `G` introduced exactly once. -/
def RootValid [DecidableEq V] (G : SimpleGraph V) (t : ℕ) (td : NiceTD V) : Prop :=
  SubtreeValid G t td ∧ td.bag = ∅ ∧ (↑td.introEdges : Set (Sym2 V)) = G.edgeSet

section Lemmas

variable [DecidableEq V] {G : SimpleGraph V} {t : ℕ}

theorem bag_subset_allVerts (td : NiceTD V) : td.bag ⊆ td.allVerts := by
  induction td with
  | leaf => exact Subset.rfl
  | introV v c ih => exact insert_subset_insert v ih
  | forgetV v c ih => exact (erase_subset v c.bag).trans ih
  | introE _ _ c ih => exact ih
  | join a b iha _ => exact iha.trans subset_union_left

theorem bag_card_le {td : NiceTD V} (h : SubtreeValid G t td) : td.bag.card ≤ t + 1 := by
  induction td with
  | leaf => simp [bag]
  | introV v c _ => exact h.2.1
  | forgetV v c ih => exact (card_erase_le).trans (ih h.2)
  | introE _ _ c ih => exact ih h.2.2.2.2
  | join a b iha _ => exact iha h.2.2.2.1

theorem introEdges_subset_edgeSet {td : NiceTD V} (h : SubtreeValid G t td) :
    (↑td.introEdges : Set (Sym2 V)) ⊆ G.edgeSet := by
  induction td with
  | leaf => simp [introEdges]
  | introV _ c ih => exact ih h.2.2
  | forgetV _ c ih => exact ih h.2
  | introE u v c ih =>
    intro e he
    simp only [introEdges, coe_insert, Set.mem_insert_iff] at he
    rcases he with rfl | he
    · exact G.mem_edgeSet.2 h.1
    · exact ih h.2.2.2.2 he
  | join a b iha ihb =>
    intro e he
    simp only [introEdges, coe_union, Set.mem_union] at he
    rcases he with he | he
    · exact iha h.2.2.2.1 he
    · exact ihb h.2.2.2.2 he

theorem endpoints_mem_allVerts {td : NiceTD V} (h : SubtreeValid G t td)
    {u v : V} (he : s(u, v) ∈ td.introEdges) :
    u ∈ td.allVerts ∧ v ∈ td.allVerts := by
  induction td with
  | leaf => simp [introEdges] at he
  | introV w c ih =>
    have ⟨hu, hv⟩ := ih h.2.2 he
    exact ⟨mem_insert_of_mem hu, mem_insert_of_mem hv⟩
  | forgetV w c ih => exact ih h.2 he
  | introE a b c ih =>
    simp only [introEdges, mem_insert] at he
    rcases he with heq | he'
    · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨bag_subset_allVerts c h.2.1, bag_subset_allVerts c h.2.2.1⟩
      · exact ⟨bag_subset_allVerts c h.2.2.1, bag_subset_allVerts c h.2.1⟩
    · exact ih h.2.2.2.2 he'
  | join a b iha ihb =>
    simp only [introEdges, mem_union] at he
    rcases he with he | he
    · have ⟨hu, hv⟩ := iha h.2.2.2.1 he
      exact ⟨mem_union_left _ hu, mem_union_left _ hv⟩
    · have ⟨hu, hv⟩ := ihb h.2.2.2.2 he
      exact ⟨mem_union_right _ hu, mem_union_right _ hv⟩

/-- Top-down outside-edge context invariant for a subtree `td`: `E_out` is a set of graph
edges disjoint from `td.introEdges` such that any endpoint in `td.allVerts` of an edge in
`E_out` lies in `td.bag`. -/
structure CtxValid (G : SimpleGraph V) (td : NiceTD V) (E_out : Set (Sym2 V)) : Prop where
  subset_edgeSet : E_out ⊆ G.edgeSet
  disjoint_intro : Disjoint (↑td.introEdges : Set (Sym2 V)) E_out
  boundary : ∀ u v, s(u, v) ∈ E_out → u ∈ td.allVerts → u ∈ td.bag

theorem ctxValid_root {td : NiceTD V} (_h : RootValid G t td) :
    CtxValid G td ∅ :=
  ⟨Set.empty_subset _, Set.disjoint_empty _, fun _ _ he => False.elim he⟩

theorem ctxValid_introV {v : V} {c : NiceTD V} {E_out : Set (Sym2 V)}
    (hsub : SubtreeValid G t (introV v c)) (hctx : CtxValid G (introV v c) E_out) :
    CtxValid G c E_out := by
  refine ⟨hctx.subset_edgeSet, hctx.disjoint_intro, fun a b hab ha => ?_⟩
  have ha' : a ∈ insert v c.bag := hctx.boundary a b hab (mem_insert_of_mem ha)
  rcases mem_insert.1 ha' with rfl | hac
  · exact False.elim (hsub.1 ha)
  · exact hac

theorem ctxValid_forgetV {v : V} {c : NiceTD V} {E_out : Set (Sym2 V)}
    (hctx : CtxValid G (forgetV v c) E_out) :
    CtxValid G c E_out := by
  refine ⟨hctx.subset_edgeSet, hctx.disjoint_intro, fun a b hab ha => ?_⟩
  exact erase_subset v c.bag (hctx.boundary a b hab ha)

theorem forgetV_no_outside_edge {v : V} {c : NiceTD V} {E_out : Set (Sym2 V)}
    (hsub : SubtreeValid G t (forgetV v c)) (hctx : CtxValid G (forgetV v c) E_out)
    (w : V) : s(v, w) ∉ E_out := by
  intro hmem
  have hv : v ∈ c.bag.erase v :=
    hctx.boundary v w hmem (bag_subset_allVerts c hsub.1)
  exact (mem_erase.1 hv).1 rfl

theorem ctxValid_introE {u v : V} {c : NiceTD V} {E_out : Set (Sym2 V)}
    (hsub : SubtreeValid G t (introE u v c)) (hctx : CtxValid G (introE u v c) E_out) :
    CtxValid G c (insert s(u, v) E_out) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Set.mem_insert_iff.1 he with rfl | he'
    · exact G.mem_edgeSet.2 hsub.1
    · exact hctx.subset_edgeSet he'
  · rw [Set.disjoint_left]
    intro e hec heout
    rcases Set.mem_insert_iff.1 heout with rfl | he'
    · exact hsub.2.2.2.1 hec
    · exact Set.disjoint_left.1 hctx.disjoint_intro (mem_insert_of_mem hec) he'
  · intro a b hab ha
    rcases Set.mem_insert_iff.1 hab with heq | hab'
    · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsub.2.1
      · exact hsub.2.2.1
    · exact hctx.boundary a b hab' ha

theorem ctxValid_join_left {a b : NiceTD V} {E_out : Set (Sym2 V)}
    (hsub : SubtreeValid G t (join a b)) (hctx : CtxValid G (join a b) E_out) :
    CtxValid G a (E_out ∪ (↑b.introEdges : Set (Sym2 V))) := by
  refine ⟨Set.union_subset hctx.subset_edgeSet (introEdges_subset_edgeSet hsub.2.2.2.2), ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro e hea heout
    rcases heout with heout | heb
    · exact Set.disjoint_left.1 hctx.disjoint_intro (mem_union_left _ hea) heout
    · exact Finset.disjoint_left.1 hsub.2.2.1 hea heb
  · intro x y hxy hx
    rcases hxy with hxy | hxy
    · exact hctx.boundary x y hxy (mem_union_left _ hx)
    · have hxb : x ∈ b.allVerts := (endpoints_mem_allVerts hsub.2.2.2.2 hxy).1
      exact hsub.2.1 (mem_inter.2 ⟨hx, hxb⟩)

theorem ctxValid_join_right {a b : NiceTD V} {E_out : Set (Sym2 V)}
    (hsub : SubtreeValid G t (join a b)) (hctx : CtxValid G (join a b) E_out) :
    CtxValid G b (E_out ∪ (↑a.introEdges : Set (Sym2 V))) := by
  refine ⟨Set.union_subset hctx.subset_edgeSet (introEdges_subset_edgeSet hsub.2.2.2.1), ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro e heb heout
    rcases heout with heout | hea
    · exact Set.disjoint_left.1 hctx.disjoint_intro (mem_union_right _ heb) heout
    · exact Finset.disjoint_right.1 hsub.2.2.1 heb hea
  · intro x y hxy hx
    rcases hxy with hxy | hxy
    · rw [← hsub.1]
      exact hctx.boundary x y hxy (mem_union_right _ hx)
    · have hxa : x ∈ a.allVerts := (endpoints_mem_allVerts hsub.2.2.2.1 hxy).1
      rw [← hsub.1]
      exact hsub.2.1 (mem_inter.2 ⟨hxa, hx⟩)

/-- `CtxValid` implies that `td.bag` separates `td.introEdges` from `E_out`. -/
theorem ctxValid_sep {td : NiceTD V} {E_out : Set (Sym2 V)}
    (hsub : SubtreeValid G t td) (hctx : CtxValid G td E_out)
    {a b c : V} (hab : s(a, b) ∈ (↑td.introEdges : Set (Sym2 V))) (hbc : s(b, c) ∈ E_out) :
    b ∈ td.bag :=
  hctx.boundary b c hbc (endpoints_mem_allVerts hsub hab).2

/-- At a join node, `a.bag` separates `a.introEdges` from `b.introEdges`. -/
theorem join_sep {a b : NiceTD V} (hsub : SubtreeValid G t (join a b))
    {x y z : V} (hxy : s(x, y) ∈ (↑a.introEdges : Set (Sym2 V)))
    (hyz : s(y, z) ∈ (↑b.introEdges : Set (Sym2 V))) :
    y ∈ a.bag :=
  hsub.2.1 (mem_inter.2 ⟨(endpoints_mem_allVerts hsub.2.2.2.1 hxy).2,
    (endpoints_mem_allVerts hsub.2.2.2.2 hyz).1⟩)

end Lemmas

end NiceTD

end URMTreewidth

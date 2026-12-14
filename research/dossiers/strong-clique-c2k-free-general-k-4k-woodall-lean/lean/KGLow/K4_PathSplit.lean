module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
  #13a `KGLow.K4_PathSplit`: Vertex-list simple paths (`IsSimplePathList`) and vertex/isolated-component
  edge-partition identities for `K4_PathFree` and `K4_P7Free` (pure Mathlib, zero `KGen`).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

/-- Simple vertex-list path in `J`. -/
def IsSimplePathList {W : Type*} (J : SimpleGraph W) (P : List W) : Prop :=
  0 < P.length ∧ P.Nodup ∧ P.IsChain J.Adj

lemma isSimplePathList_reverse {W : Type*} {J : SimpleGraph W} {P : List W}
    (hP : IsSimplePathList J P) : IsSimplePathList J P.reverse :=
  ⟨by simp [hP.1], List.nodup_reverse.mpr hP.2.1,
    List.isChain_reverse.mpr (hP.2.2.imp fun _ _ h => h.symm)⟩

lemma card_filter_mem_edgeFinset_eq_degree {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (v : W) :
    (J.edgeFinset.filter fun e => v ∈ e).card = J.degree v := by
  rw [← J.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij (fun y _ => s(v, y)) ?_ ?_ ?_
  · intro y hy
    exact Finset.mem_filter.mpr
      ⟨(J.mem_edgeFinset).mpr ((J.mem_neighborFinset v y).mp hy), Sym2.mem_mk_left v y⟩
  · intro y₁ _ y₂ hy₂ heq
    have hne := (J.ne_of_adj ((J.mem_neighborFinset v y₂).mp hy₂)).symm
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨hxy, _⟩
    · exact h
    · exact absurd hxy.symm hne
  · intro e he
    obtain ⟨heJ, hve⟩ := Finset.mem_filter.mp he
    rcases e with ⟨a, b⟩
    have hadj : J.Adj a b := (J.mem_edgeFinset).mp heJ
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨b, (J.mem_neighborFinset v b).mpr hadj, rfl⟩
    · exact ⟨a, (J.mem_neighborFinset v a).mpr hadj.symm, Sym2.eq_swap⟩

lemma two_mul_edges_erase_vertex {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (v : W) :
    2 * J.edgeFinset.card =
      2 * (J.induce {x : W | x ≠ v}).edgeFinset.card + 2 * J.degree v := by
  have hpart := Finset.card_filter_add_card_filter_not (s := J.edgeFinset) (p := fun e => v ∈ e)
  have hv_deg := card_filter_mem_edgeFinset_eq_degree J v
  have hnot_eq : (J.edgeFinset.filter fun e => v ∉ e).card =
      (J.induce {x : W | x ≠ v}).edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hadj : J.Adj a b := ((J.induce {x : W | x ≠ v}).mem_edgeFinset).mp he
      refine Finset.mem_filter.mpr ⟨(J.mem_edgeFinset).mpr hadj, fun hmem => ?_⟩
      rcases Sym2.mem_iff.mp hmem with h | h <;> [exact ha h.symm; exact hb h.symm]
    · intro _ _ _ _ heq; exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      obtain ⟨heJ, hv⟩ := Finset.mem_filter.mp he
      rcases e with ⟨a, b⟩
      have hadj : J.Adj a b := (J.mem_edgeFinset).mp heJ
      have ha : a ≠ v := fun h => hv (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ v := fun h => hv (h ▸ Sym2.mem_mk_right a b)
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ((J.induce {x : W | x ≠ v}).mem_edgeFinset).mpr hadj, rfl⟩
  omega

lemma two_mul_edges_split_isolated {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (S : Finset W)
    (hiso : ∀ x ∈ S, ∀ y, J.Adj x y → y ∈ S) :
    2 * J.edgeFinset.card =
      2 * (J.induce (S : Set W)).edgeFinset.card +
      2 * (J.induce {x : W | x ∉ S}).edgeFinset.card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := J.edgeFinset) (p := fun e => ∀ v ∈ e, v ∈ S)
  have hS : (J.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card =
      (J.induce (S : Set W)).edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine Finset.mem_filter.mpr ⟨(J.mem_edgeFinset).mpr (((J.induce (S : Set W)).mem_edgeFinset).mp he), ?_⟩
      intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
    · intro _ _ _ _ heq; exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      obtain ⟨heJ, hall⟩ := Finset.mem_filter.mp he
      rcases e with ⟨a, b⟩
      exact ⟨s(⟨a, hall a (Sym2.mem_mk_left a b)⟩, ⟨b, hall b (Sym2.mem_mk_right a b)⟩),
        ((J.induce (S : Set W)).mem_edgeFinset).mpr ((J.mem_edgeFinset).mp heJ), rfl⟩
  have hSc : (J.edgeFinset.filter fun e => ¬ ∀ v ∈ e, v ∈ S).card =
      (J.induce {x : W | x ∉ S}).edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine Finset.mem_filter.mpr ⟨(J.mem_edgeFinset).mpr (((J.induce {x : W | x ∉ S}).mem_edgeFinset).mp he), ?_⟩
      intro hall; exact ha (hall a (Sym2.mem_mk_left a b))
    · intro _ _ _ _ heq; exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      obtain ⟨heJ, hnot⟩ := Finset.mem_filter.mp he
      rcases e with ⟨a, b⟩
      have hadj : J.Adj a b := (J.mem_edgeFinset).mp heJ
      have ha : a ∉ S := fun haS => hnot fun v hv => by
        rcases Sym2.mem_iff.mp hv with hva | hvb
        · exact hva ▸ haS
        · exact hvb ▸ hiso a haS b hadj
      have hb : b ∉ S := fun hbS => hnot fun v hv => by
        rcases Sym2.mem_iff.mp hv with hva | hvb
        · exact hva ▸ hiso b hbS a hadj.symm
        · exact hvb ▸ hbS
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ((J.induce {x : W | x ∉ S}).mem_edgeFinset).mpr hadj, rfl⟩
  omega

end
end KGLow

import MathProofs.HasseJump.BagLeafPairCut

/-! # One simultaneous round of k-improvement

An affordable shore keeps every improved arc from its outputs inside
its inputs. Thus a second round cannot add any new pair. Materialize
the edge set before exposing it to further graph queries.
-/

namespace HasseJump.Frontier.Detour.Leaf.Improve
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {x y : Fin n} {g : GuideTree n}
  {I O : Area n}

theorem forcedPair_sym (sym : ∀ a b, G a b = G b a) (a b : Fin n) :
    forcedPair G k a b = forcedPair G k b a := by
  by_cases ne : a = b
  · rw [ne]
  have ne : a ≠ b := ne
  cases h : forcedPair G k a b with
  | false =>
    obtain ⟨_,_,gap⟩ := gap_of_false ne h
    exact ((gap.flip sym).blocks ne.symm).symm
  | true =>
    cases e : forcedPair G k b a with
    | true => rfl
    | false =>
      obtain ⟨_,_,gap⟩ := gap_of_false ne.symm e
      exact h.symm.trans ((gap.flip sym).blocks ne)

def improve (G : Fin n → Fin n → Bool) (k : ℕ) : Fin n → Fin n → Bool :=
  let R := (univ : Finset (Fin n × Fin n)).filter fun v =>
    G v.1 v.2 = true ∨ (v.1 ≠ v.2 ∧ forcedPair G k v.2 v.1 = true)
  fun a b => decide ((a,b) ∈ R)

theorem improve_iff : improve G k x y = true ↔
    G x y = true ∨ (x ≠ y ∧ forcedPair G k y x = true) := by
  simp [improve]

theorem improve_sym (sym : ∀ a b, G a b = G b a) :
    ∀ a b, improve G k a b = improve G k b a := by
  intro a b
  apply Bool.eq_iff_iff.mpr
  rw [improve_iff,improve_iff,sym a b,ne_comm,forcedPair_sym sym b a]

theorem Gap.preserve (h : Gap G k x y I O) : Gap (improve G k) k x y I O := by
  refine ⟨h.out,h.inside,?_,h.size⟩
  intro a ma b e
  rcases improve_iff.mp e with old | ⟨ne,hit⟩
  · exact h.closed _ ma _ old
  by_contra off
  have cut : Gap G k b a I O := ⟨off,ma,h.closed,h.size⟩
  exact Bool.false_ne_true ((cut.blocks ne.symm).symm.trans hit)

theorem improve_stable : improve (improve G k) k = improve G k := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [improve_iff]
  refine ⟨?_,Or.inl⟩
  rintro (old | ⟨ne,hit⟩)
  · exact old
  cases e : forcedPair G k b a with
  | true => exact improve_iff.mpr (.inr ⟨ne,e⟩)
  | false =>
    obtain ⟨_,_,gap⟩ := gap_of_false ne.symm e
    exact (Bool.false_ne_true ((gap.preserve.blocks ne.symm).symm.trans hit)).elim

theorem improve_covers (link : g.Linked) (all : g.names = univ) (small : Small k g)
    (edges : g.Covers G) : g.Covers (improve G k) := by
  intro a ma b mb e
  rcases improve_iff.mp e with h | ⟨_,h⟩
  · exact edges a ma b mb h
  obtain ⟨W,m,p,q⟩ := forcedPair_host link all edges small h
  exact ⟨W,m,q,p⟩

theorem improve_width :
    TreewidthLE (fun x y => improve G k x y = true) k ↔ TreewidthLE (fun x y => G x y = true) k := by
  refine ⟨Exact.Completion.restrictWidth (fun _ _ h => improve_iff.mpr (.inl h)),?_⟩
  intro w
  obtain ⟨t,l,a,c,s⟩ := Select.Fatness.from_treewidth (G := G) (fun _ _ e => e) w
  obtain ⟨D,_⟩ := GuideTree.decomposition (R := fun x y => improve G k x y = true)
    (fun _ _ e => e) l a (improve_covers l a s c) s
  exact ⟨D⟩

theorem all_trials_cost :
    (∑ a : Fin n, ∑ b : Fin n, (trial G k a b).2.2) ≤ n * (n * ((k+1) * scanBound n k)) := by
  have charge := fun a b : Fin n => trial_cost (G := G) (k := k) (x := a) (y := b)
  have le := sum_le_sum (s := (univ : Area n)) fun a _ =>
    sum_le_sum (s := (univ : Area n)) fun b _ => charge a b
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using le

end HasseJump.Frontier.Detour.Leaf.Improve

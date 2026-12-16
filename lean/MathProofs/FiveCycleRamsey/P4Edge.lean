import MathProofs.FiveCycleRamsey.P4
import Mathlib.Combinatorics.SimpleGraph.Finite

open Finset
namespace C5Radius
variable {V : Type*} (G : SimpleGraph V)

theorem tri_busy {u : V} (h : Tri G u) : Busy G u := by
  obtain ⟨a, b, ua, ub, ab⟩ := h
  exact ⟨a, b, ua, ub, ab.ne⟩

variable [LinearOrder V]

def Own (u v : V) : Prop :=
  G.Adj u v ∧ ((Tri G u ∧ (colorP4 G u + 1) % 3 = colorP4 G v) ∨
    (¬ Busy G u ∧ (Busy G v ∨ u < v)))

theorem own_exists (h : NoP4 G) {u v : V} (uv : G.Adj u v) :
    Own G u v ∨ Own G v u := by
  by_cases t : Tri G u
  · obtain ⟨w, uw, vw⟩ := tri_edge_share G h uv t
    have tv : Tri G v := ⟨u, w, uv.symm, vw, uw⟩
    have ne := colorP4_proper G h uv
    have a := colorP4_lt G u
    have b := colorP4_lt G v
    have hop : (colorP4 G u + 1) % 3 = colorP4 G v ∨
        (colorP4 G v + 1) % 3 = colorP4 G u := by omega
    rcases hop with hh | hh
    · exact Or.inl ⟨uv, Or.inl ⟨t, hh⟩⟩
    · exact Or.inr ⟨uv.symm, Or.inl ⟨tv, hh⟩⟩
  by_cases bu : Busy G u
  · have nv : ¬ Busy G v := fun bv => t (busy_pair_tri G h uv bu bv)
    exact Or.inr ⟨uv.symm, Or.inr ⟨nv, Or.inl bu⟩⟩
  by_cases bv : Busy G v
  · exact Or.inl ⟨uv, Or.inr ⟨bu, Or.inl bv⟩⟩
  rcases lt_or_gt_of_ne uv.ne with q | q
  · exact Or.inl ⟨uv, Or.inr ⟨bu, Or.inr q⟩⟩
  · exact Or.inr ⟨uv.symm, Or.inr ⟨bv, Or.inr q⟩⟩

theorem own_unique (h : NoP4 G) {u v w : V}
    (uv : Own G u v) (uw : Own G u w) : v = w := by
  rcases uv.2 with ⟨tu, p⟩ | ⟨n, _⟩
  · rcases uw.2 with ⟨_, q⟩ | ⟨n, _⟩
    · obtain ⟨k, uk, vk⟩ := tri_edge_share G h uv.1 tu
      rcases triangle_neighbors G h uv.1 uk vk uw.1 with eq | eq
      · exact eq.symm
      · subst w
        exact (colorP4_proper G h vk (p.symm.trans q)).elim
    · exact (n (tri_busy G tu)).elim
  · exact not_busy_unique G n uv.1 uw.1

theorem p4_edges_le [Fintype V] [DecidableRel G.Adj] (h : NoP4 G) :
    G.edgeFinset.card ≤ Fintype.card V := by
  classical
  have exists_owner (e : G.edgeSet) : ∃ u v, Own G u v ∧ (e : Sym2 V) = s(u, v) := by
    obtain ⟨z, hz⟩ := e
    induction z using Sym2.ind with
    | h u v =>
      rcases own_exists G h (G.mem_edgeSet.mp hz) with p | p
      · exact ⟨u, v, p, rfl⟩
      · exact ⟨v, u, p, Sym2.eq_swap⟩
  let f (e : G.edgeSet) := Classical.choose (exists_owner e)
  have hF (e : G.edgeSet) : ∃ v, Own G (f e) v ∧ (e : Sym2 V) = s(f e, v) :=
    Classical.choose_spec (exists_owner e)
  have inj : Function.Injective f := by
    intro a b eq
    obtain ⟨v, o, ea⟩ := hF a
    obtain ⟨w, t, eb⟩ := hF b
    have vw := own_unique G h o (eq.symm ▸ t)
    apply Subtype.ext
    rw [ea, eb, eq, vw]
  simpa [SimpleGraph.edgeFinset] using Fintype.card_le_of_injective f inj

end C5Radius

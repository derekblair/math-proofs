import TQ.Main

/-! Corollary: every bipartite finite connected distance-regular graph is strongly tame
(Peter's bipartite argument, also a special case of `stronglyTame_of_a_eq_zero`). -/

open Finset SimpleGraph

set_option linter.unusedSectionVars false

namespace TQ

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {b c a : ℕ → ℕ}

/-- Along a walk, a proper 2-colouring alternates. -/
theorem walk_parity (col : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v) :
    ((col u).val + p.length) % 2 = (col v).val % 2 := by
  induction p with
  | nil => simp
  | @cons u u' v h q ih =>
    rw [Walk.length_cons]
    have hne : (col u).val ≠ (col u').val := fun h' => col.valid h (Fin.ext h')
    have h1 := (col u).isLt
    have h2 := (col u').isLt
    omega

/-- In a connected bipartite graph no neighbour of `y` is at distance `d(x,y)` from `x`. -/
theorem a_eq_zero_of_bipartite (hc : G.Connected) (hbip : G.IsBipartite) (x y : V) :
    #{w ∈ G.neighborFinset y | G.dist x w = G.dist x y} = 0 := by
  obtain ⟨col⟩ := hbip
  rw [card_eq_zero, filter_eq_empty_iff]
  intro w hw hd
  have hadj : G.Adj w y := ((mem_neighborFinset _ _ _).1 hw).symm
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist x w
  have e1 := walk_parity col p
  have e2 := walk_parity col (q.concat hadj)
  rw [Walk.length_concat, hq, hd] at e2
  rw [hp] at e1
  omega

/-- **Corollary.** Every bipartite finite connected distance-regular graph is strongly tame at every pair. -/
theorem stronglyTame_of_bipartite (hG : IsDRG G b c a) (hbip : G.IsBipartite) (x y : V) :
    StronglyTame G x y := by
  apply stronglyTame_of_a_eq_zero hG x y
  rw [← hG.ha x y]
  exact a_eq_zero_of_bipartite hG.conn hbip x y

end TQ

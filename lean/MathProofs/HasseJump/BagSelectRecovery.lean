import MathProofs.HasseJump.BagSelectCensus

/-! # Layout bounds and recovery

The optimal decomposition with linked bags is the remaining graph
premise for these statements. The layout may bear no resemblance to it.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset Detour.Patch Detour.Select

variable {P : Poset} {b p k : ℕ} {L : Finset (Detour.Area P.code.N)}
  {vs : List (Fin P.code.N)} {offer : ℕ → Source P.code.N}

theorem layout_length (size : ∀ C ∈ L, C.card ≤ p) :
    (panel P vs k (offers L b k)).length ≤
      let q := listBound P.code.N L.card p b k
      (1 + vs.length * (q + q*q)) * 2^(k+1) + 1 := by
  apply panel_length
  induction vs with
  | nil => exact offers_card size _
  | cons v vs ih => exact ⟨offers_card size _,ih⟩

theorem layout_iff (tree : Layout (graph P) b L univ)
    (fit : treewidth (HasseAdj P.code.rel) ≤ k → Compatible P k (Linked (graph P)))
    (nd : vs.Nodup) (all : vs.toFinset = univ) :
    accepts P (panel P vs k (offers L b k)) k = true ↔ treewidth (HasseAdj P.code.rel) ≤ k :=
  selected_iff (linked_down _) (linked_empty _) fit nd all (tree.supplies k vs)

theorem layout_joint (tree : Layout (graph P) b L univ)
    (fit : Compatible P k (Linked (graph P))) (best : k = treewidth (HasseAdj P.code.rel))
    (nd : vs.Nodup) (all : vs.toFinset = univ)
    {test : Incidence.Coded.Question → Bool} (valid : Incidence.Coded.Correct test) :
    Incidence.Coded.Review.check test (P,recover P vs (offers L b)) = ((true,true),true) ∧
      (recover P vs (offers L b)).2.2.2.length = 2*P.code.N+1 :=
  selected_joint (offer := offers L b) (linked_down _) (linked_empty _) fit nd all
    (tree.supplies k vs) best valid

theorem counted_joint (tree : Layout (graph P) b L univ)
    (fit : Compatible P k (Linked (graph P))) (best : k = treewidth (HasseAdj P.code.rel))
    (nd : vs.Nodup) (all : vs.toFinset = univ)
    (check : Along (Counted (graph P) k (offer k) (nearBit L b)) vs)
    {test : Incidence.Coded.Question → Bool} (valid : Incidence.Coded.Correct test) :
    Incidence.Coded.Review.check test (P,recover P vs offer) = ((true,true),true) ∧
      (recover P vs offer).2.2.2.length = 2*P.code.N+1 :=
  selected_joint (offer := offer) (linked_down _) (linked_empty _) fit nd all
    (check.imp fun _ h => tree.counted (graph_sym P) h) best valid

end HasseJump.Frontier.Exact.Corridor

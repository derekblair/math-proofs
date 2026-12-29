import MathProofs.HasseJump.ExpressionProbeMachine
import MathProofs.HasseJump.ExpressionProbeZero
import MathProofs.HasseJump.ExpressionExteriorSharp

/-! # The permutation found by discovery can cost an extra colour

The first two leaves of the separated matching are the two sources.
Their balanced cuts both have price zero. The first tie puts vertex
two next. This occurs for every service satisfying Returns.
-/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param Finset
open Profiles (target width)
open Exterior.Matching (diagram neighbours two sharp)
open Cuts.Numeric (code)

private def terminals : Finset (Fin 4) := {0,1}

private theorem dominated : ∀ x : Fin 4, ∃ y ∈ terminals, x = y ∨ target false (diagram 2) x y := by
  intro x
  have small : ∀ i : Fin 4, ∃ j ∈ terminals, i = j ∨ j.val+2 = i.val := by decide
  obtain ⟨y,m,e⟩ := small x
  refine ⟨y,m,e.imp_right fun h => ?_⟩
  rcases (neighbours (m := 2) false x y).mpr (.inr h) with a | a
  · exact a
  · exact Cuts.reverse false (diagram 2) rfl y x a

private theorem pair_reply {f : Numeric.Service} (ok : Numeric.Returns f)
    (S : Finset (Fin 4)) (closed : ∀ i j : Fin 4, i.val+2 = j.val → (i ∈ S ↔ j ∈ S)) :
    f (diagram 2,[0,1],code (terminals ∩ S)) = (code S,[],[]) := by
  refine Numeric.flat_reply ok (diagram 2) terminals S dominated ?_
  intro i j h
  rcases (neighbours (m := 2) false i j).mp (.inl h) with e | e
  · exact closed i j e
  · exact (closed j i e).symm

theorem first_pair {f : Numeric.Service} (ok : Numeric.Returns f) :
    Numeric.chooseCut f (diagram 2,[0,1]) = ([0,2],[],[]) := by
  have a : f (diagram 2,[0,1],[]) = ([],[],[]) := pair_reply ok ∅ (by decide)
  have b : f (diagram 2,[0,1],[0]) = ([0,2],[],[]) := pair_reply ok {0,2} (by decide)
  have c : f (diagram 2,[0,1],[1]) = ([1,3],[],[]) := pair_reply ok {1,3} (by decide)
  have d : f (diagram 2,[0,1],[0,1]) = ([0,1,2,3],[],[]) := pair_reply ok univ (by decide)
  change Numeric.winner ([f (diagram 2,[0,1],[]),f (diagram 2,[0,1],[0]),
    f (diagram 2,[0,1],[1]),f (diagram 2,[0,1],[0,1])].filter (Numeric.accepts [0,1])) = _
  rw [a,b,c,d] <;> rfl

theorem pairs_order {f : Numeric.Service} (ok : Numeric.Returns f) :
    (Numeric.final f (diagram 2)).2 = [0,1,2,3] := by
  -- Four ticks peel and emit 0, then peel and emit 1.
  change ((Numeric.tick f (diagram 2))^[4]
    (Numeric.advance 4 ([([2,3],[0,1])],[0,1]) (Numeric.chooseCut f (diagram 2,[0,1])))).2 = _
  rw [first_pair ok] <;> rfl

theorem gap (d : Bool) :
    width d (diagram 2) = 2 ∧
    Exterior.winner d (Exterior.ordered (diagram 2) (permutation (diagram 2))) = 3 := by
  have eq : permutation (diagram 2) = List.range 4 := pairs_order service_spec
  rw [eq]
  exact ⟨two d (m := 2) (by decide),sharp d (m := 2) (by decide)⟩

end HasseJump.Clique.Search.Probe.Table

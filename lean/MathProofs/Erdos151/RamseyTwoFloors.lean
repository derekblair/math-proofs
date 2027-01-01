import MathProofs.Erdos151.RamseyQuiet63
import MathProofs.Erdos151.RamseyActiveFloors

/-! Only two cap-seven floors are needed at order 63. The 27-vertex
one is weaker than the corresponding field of ActiveCuts.Inputs. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace ActiveCuts

def atLeast81 (n : ℕ) : ℕ := if n = 27 then 81 else cutFloor 7 n

theorem nine_of_81 {V : Type*} [Fintype V] (p : Floor V 7 27 81)
    (S : Finset V) : RamseyOn S 36 9 := by
  have f : Floor V 8 36 145 := by
    intro G U h n
    have low (v) (i : v ∈ U) :
        2 * atLeast81 (dual G U v).card ≤ mass G (dual G U v) := by
      unfold atLeast81
      split
      next eq => exact p (h.away i) eq
      exact (h.away i).seven_cut_floor
    exact h.raise_floor (e := 145) n atLeast81 low 16 162 (by decide) (by decide)
      (by decide +kernel)
  exact ramsey_of_floor f (by decide) S

end ActiveCuts

theorem bound_from_two_floors {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V)
    (p : ActiveCuts.Floor V 7 27 81) (q : ActiveCuts.Floor V 7 29 102) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_quiet63 G hk n h (ActiveCuts.ramsey_of_floor q (by decide))
    (ActiveCuts.nine_of_81 p)

theorem bound_from_active63 {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (p : ActiveCuts.Inputs V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_two_floors G hk n h (fun a size => (by decide : 2 * 81 ≤ 2 * 83).trans
    (p.at27 a size)) p.at29

end Erdos151

import MathProofs.Erdos151.RamseyActivePair
import MathProofs.Erdos151.RamseyActiveFortyTwo

/-! The two transfers for order 64 via exact counts of surviving core edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace ActiveCuts

variable {V : Type*} [Fintype V] {G F : SimpleGraph V}

theorem finish64 (hk : G.CliqueFree 4) (bd : Bounded G) (core : Core G F)
    (n : 64 ≤ Fintype.card V) : HasFree G 13 := by
  have steps : Steps G F 42 :=
    ⟨fun _ => free42 core hk bd,fun _ => free35 core hk bd⟩
  exact steps.finish (by decide) hk bd core n

end ActiveCuts

/-- The H = 13 target from order 64, without additional finite inputs. -/
theorem bound_from_64 {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 64 ≤ Fintype.card V) (h : H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  transversal_of_core_case G hk h fun _ bd core => ActiveCuts.finish64 hk bd core n

end Erdos151

import MathProofs.DyadicRank.StoredNumberTransport

/-! Taking a unit tangent in a named register recovers even unscaled
adjoints at zero inputs. No assumption on the last contents of any
other register, or on the order of the finite type, is needed. -/
noncomputable section
namespace DyadicRank.StoredNumber
open Tape (Code jet run sweep sweep_correct dot stacked stacked_spec)
variable {I R : Type} [DecidableEq I] [Fintype I] [CommRing R]

def unitAt (i j : I) : R := if j = i then 1 else 0

theorem unit_eq (ps : Code I) (x : I → R) (j i : I) :
    (stacked j ps x).2.1 i = (run ps (jet x (unitAt i)) j).snd := by
  rw [(stacked_spec _ _ _).2.1,← sweep_correct]
  simp only [dot,unitAt,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq']

theorem adjoint_eq (e : I ≃ I) (ps : Code I) (x : I → R) (j i : I) :
    (stacked (e j) (code e ps) (move e x)).2.1 (e i) = (stacked j ps x).2.1 i := by
  have he : jet (move e x) (unitAt (e i)) = move e (jet x (unitAt i)) := by
    funext v
    obtain ⟨v,rfl⟩ := e.surjective v
    rw [at_move]
    simp only [jet,unitAt,e.injective.eq_iff,at_move]
    rfl
  rw [unit_eq,unit_eq,he,run_eq]

end DyadicRank.StoredNumber

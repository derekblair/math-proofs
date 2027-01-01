import MathProofs.DyadicRank.StoredPadCallSize
import MathProofs.DyadicRank.StoredPadSieveRun
import MathProofs.DyadicRank.StoredPadValue

/-! Every leaf calls the same arity-p program, changing only the
formulas used to initialize the private copy of its file. -/
noncomputable section
namespace DyadicRank.StoredPad
open StoredJet (Program Site)
open StoredBuild (Independent)
open StoredCut (grow multiplier)
open Sieve.Pinned (middleInputs)
variable {n p q L : ℕ} {N : Route.Input n}

def reduce (a : Fin n) (P : Program (n+n) p) : Program n p :=
  build p (middleInputs n p) fun zs => call (grow p 2) P (inputs a zs)

def budget (n p L : ℕ) := (charge (n+n) p (grow p 2) L+1)*multiplier p

set_option maxHeartbeats 1600000 in
theorem reduce_spec (a : Fin n) {P : Program (n+n) p}
    (hp : Independent (hostList N a) L q P) (v : Site n p → DualNumber (ZMod q)) :
    Works (reduce a P) v (StoredCut.polynomial N p (DualNumber (ZMod q)) v) (budget n p L) := by
  have hg := StoredCut.grow_start p 2
  have hh : 1 ≤ grow p 2 := (show 1 ≤ 2 by decide).trans hg
  let F := fun zs => call (grow p 2) P (inputs a zs)
  rw [StoredCut.apply_poly,← StoredJet.literal N v (StoredCut.leafSum N v) (fun _ => rfl)]
  refine build_spec (a := 2) (h := grow p 2) (L := charge (n+n) p (grow p 2) L)
    v p (middleInputs n p) F (StoredCut.leafSum N v)
    (fun _ _ => ⟨True.intro,le_rfl⟩) le_rfl ?_
  intro zs hl hz
  have hs := inputs_small a hg zs hz
  have he := call_eq P hh hs v
  rw [hp.1,padded_eq N a v zs hl] at he
  exact ⟨he,call_fits hp.2 hh hs⟩

theorem reduce_valid (a : Fin n) {P : Program (n+n) p}
    (hp : Independent (hostList N a) L q P) :
    StoredPhysical.Valid N (budget n p L) q (reduce a P) := by
  refine ⟨?_,(reduce_spec a hp 0).2⟩
  intro v
  exact ((reduce_spec a hp v).1 (Tape.Formula.initial _ v) (fun _ => rfl)).2

end DyadicRank.StoredPad

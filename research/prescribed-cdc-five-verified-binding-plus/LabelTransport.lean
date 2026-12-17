import EnvelopeBridge
import FluxSemantics

namespace MarkedTreeCut
universe u v
variable {L : Type u} {C : Type v} [AddCommGroup C] [DecidableEq L]

def permuteBranch (e : L ≃ L) : Branch L → Branch L
  | .leaf i => .leaf (e i)
  | .fork x y => .fork (permuteBranch e x) (permuteBranch e y)

theorem permuteBranch_inverse (e : L ≃ L) (x : Branch L) :
    permuteBranch e.symm (permuteBranch e x) = x := by
  induction x with
  | leaf i => simp [permuteBranch]
  | fork x y ihx ihy => simp [permuteBranch,ihx,ihy]

def permuteFlux (e : L ≃ L) (f : L → C) : L → C := fun j => f (e.symm j)

theorem permuteFlux_inverse (e : L ≃ L) (f : L → C) :
    permuteFlux e.symm (permuteFlux e f)=f := by
  funext j
  simp [permuteFlux]

theorem permute_point (e : L ≃ L) (i : L) (a : C) :
    permuteFlux e (pointFlux i a) = pointFlux (e i) a := by
  funext j
  have h : e.symm j=i ↔ j=e i := by
    constructor
    · intro h
      rw [←h,e.apply_symm_apply]
    · intro h
      rw [h,e.symm_apply_apply]
  simp only [permuteFlux,pointFlux,h]

theorem flow_permutes (e : L ≃ L) {x : Branch L} {c : C} {f : L → C}
    (h : Flow x c f) : Flow (permuteBranch e x) c (permuteFlux e f) := by
  induction h with
  | leaf i ha =>
    rw [permuteBranch,permute_point]
    exact Flow.leaf _ ha
  | fork hx hy hne ihx ihy =>
    exact Flow.fork ihx ihy hne

theorem flow_permutes_iff (e : L ≃ L) (x : Branch L) (c : C) (f : L → C) :
    Flow (permuteBranch e x) c (permuteFlux e f) ↔ Flow x c f := by
  constructor
  · intro h
    simpa only [permuteBranch_inverse,permuteFlux_inverse] using flow_permutes e.symm h
  · exact flow_permutes e

theorem optimum_permutes (e : L ≃ L) (σ : L → Bool)
    (x : Branch L) (b : Bool) : optimum σ (permuteBranch e x) b = optimum (σ ∘ e) x b := by
  induction x generalizing b with
  | leaf i => rfl
  | fork x y ihx ihy => simp only [permuteBranch,optimum,ihx,ihy]

theorem envelope_permutes (e : L ≃ L) (σ : L → Bool)
    (x : Branch L) : envelope 4 σ (permuteBranch e x) = envelope 4 (σ ∘ e) x := by
  simp only [envelope,optimum_permutes]

theorem envelope_complement_swaps (σ : L → Bool) (x : Branch L) :
    envelope 4 (fun i => !(σ i)) x = (envelope 4 σ x).swap := by
  simp only [envelope,complement_optimum,Bool.not_false,Bool.not_true,Prod.swap]

#print axioms flow_permutes_iff
#print axioms optimum_permutes
#print axioms envelope_complement_swaps
end MarkedTreeCut

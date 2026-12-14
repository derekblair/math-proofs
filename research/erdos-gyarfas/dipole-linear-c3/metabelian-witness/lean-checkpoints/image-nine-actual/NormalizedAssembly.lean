import TypedChart
import AtlasTraceCheck

namespace NineAdapter
open SignedSlitRows
open AtlasTraceCheck

variable {G J : Type} [AddCommGroup G] [AddCommGroup J]

/-- A single pair of chart coordinates for the actual ambient image. -/
theorem normalizedInc_injective (T : G ≃+ G) (φ : image T ≃+ J) :
    Function.Injective (AtlasTraceCheck.inc T φ) := by
  intro u v h
  apply φ.symm.injective
  exact Subtype.ext h

theorem normalizedInc_mem (T : G ≃+ G) (φ : image T ≃+ J) (u : J) :
    AtlasTraceCheck.inc T φ u ∈ image T := (φ.symm u).property

theorem normalizedInc_proper (T : G ≃+ G) (φ : image T ≃+ J) {a : G}
    (h : a ∉ image T) (u : J) : a ≠ AtlasTraceCheck.inc T φ u := by
  intro hv
  exact h (hv.symm ▸ normalizedInc_mem T φ u)

/-- Coded parameters on the actual displacement image, without certifying
any trace, root, or branch by a semantic assumption. -/
structure NormalizedCodes (T : G ≃+ G) (a b : G) (φ : image T ≃+ J)
    (action : J → J) (left right : J) : Prop where
  action_eq : ∀ z, (normalized T a b φ 0).e z = action z
  left_eq : (normalized T a b φ 0).left = left
  right_eq : (normalized T a b φ 0).right = right

theorem ambientCyclicOfCodes (T : G ≃+ G) (a b : G) (φ : image T ≃+ ZMod 9)
    (p : CyclicParams) (codes : NormalizedCodes T a b φ p.action p.left p.right)
    (ha : a ∉ image T) (hb : b ∉ image T) :
    CyclicAmbient p T a b (AtlasTraceCheck.inc T φ) := by
  refine ⟨normalizedInc_injective T φ,?_,?_,?_,
    normalizedInc_proper T φ ha,normalizedInc_proper T φ hb⟩
  · intro z
    have h := (normalized T a b φ 0).intertwine z
    simpa only [codes.action_eq] using h
  · have h := (normalized T a b φ 0).left_spec
    rw [codes.left_eq] at h
    exact h.symm
  · have h := (normalized T a b φ 0).right_spec
    rw [codes.right_eq] at h
    exact h.symm

theorem ambientPairOfCodes (T : G ≃+ G) (a b : G) (φ : image T ≃+ Grid3)
    (p : PairParams) (codes : NormalizedCodes T a b φ p.action p.left p.right)
    (ha : a ∉ image T) (hb : b ∉ image T) :
    PairAmbient p T a b (AtlasTraceCheck.inc T φ) := by
  refine ⟨normalizedInc_injective T φ,?_,?_,?_,
    normalizedInc_proper T φ ha,normalizedInc_proper T φ hb⟩
  · intro z
    have h := (normalized T a b φ 0).intertwine z
    simpa only [codes.action_eq] using h
  · have h := (normalized T a b φ 0).left_spec
    rw [codes.left_eq] at h
    exact h.symm
  · have h := (normalized T a b φ 0).right_spec
    rw [codes.right_eq] at h
    exact h.symm

/-- A family of literal numeric programs is tied to one normalized chart.
Only the start may vary with the fork's stored start code. -/
structure ProgramsFit {J : Type} (Q : List Nat → SlitModelTrace.Parameters J)
    (action : J → J) (left right : J) : Prop where
  left_eq : ∀ s, (Q s).left = left
  right_eq : ∀ s, (Q s).right = right
  action_eq : ∀ s z, (Q s).forward z = action z
  inverse : ∀ s z, (Q s).forward ((Q s).backward z) = z

/-- Genuine odd cyclic-image slit: checked finite trace and payload together
produce a simple dyadic cycle, with no per-fork hypotheses. -/
theorem normalizedCyclicCycle
    (T : G ≃+ G) (a b : G) (φ : image T ≃+ ZMod 9)
    (p : CyclicParams) (codes : NormalizedCodes T a b φ p.action p.left p.right)
    (ha : a ∉ image T) (hb : b ∉ image T) (odd : Nat.card G % 2 = 1)
    (Q : List Nat → SlitModelTrace.Parameters (ZMod 9))
    (fit : ProgramsFit Q p.action p.left p.right)
    (D : NineDag.Dag) (E : Payload) (hD : NineDag.checkDag D = true)
    (hE : checkPayload p.spec D E = true)
    (hT : checkAll Q NineModelParameters.encodeC D E = true)
    (hRoot : E[0]?.map Evidence.basis = some [[0,0,9]]) :
    MetabelianTape.ExistsDyadicCycle (SlitRealizedProfile.adjacency T a b) := by
  let inc := AtlasTraceCheck.inc T φ
  have model := ambientCyclicOfCodes T a b φ p codes ha hb
  refine cyclicTypedChart p T a b inc model odd _ (SlitRealizedProfile.holds inc a b) hD hE ?_ hRoot
  exact nodes_realize T a b φ Q NineModelParameters.encodeC
    (cyclicEval p a b inc) NineModelParameters.encodeC_len (NineModelParameters.evalC a b inc)
    (fun s => codes.left_eq.trans (fit.left_eq s).symm)
    (fun s => codes.right_eq.trans (fit.right_eq s).symm)
    (fun s z => (codes.action_eq z).trans (fit.action_eq s z).symm)
    fit.inverse D E hT

/-- Genuine odd elementary-image slit: checked finite trace and payload together
produce a simple dyadic cycle, with no per-fork hypotheses. -/
theorem normalizedPairCycle
    (T : G ≃+ G) (a b : G) (φ : image T ≃+ Grid3)
    (p : PairParams) (codes : NormalizedCodes T a b φ p.action p.left p.right)
    (ha : a ∉ image T) (hb : b ∉ image T) (odd : Nat.card G % 2 = 1)
    (Q : List Nat → SlitModelTrace.Parameters Grid3)
    (fit : ProgramsFit Q p.action p.left p.right)
    (D : NineDag.Dag) (E : Payload) (hD : NineDag.checkDag D = true)
    (hE : checkPayload p.spec D E = true)
    (hT : checkAll Q NineModelParameters.encodeE D E = true)
    (hRoot : E[0]?.map Evidence.basis = some [[0,0,3,0],[0,0,0,3]]) :
    MetabelianTape.ExistsDyadicCycle (SlitRealizedProfile.adjacency T a b) := by
  let inc := AtlasTraceCheck.inc T φ
  have model := ambientPairOfCodes T a b φ p codes ha hb
  refine pairTypedChart p T a b inc model odd _ (SlitRealizedProfile.holds inc a b) hD hE ?_ hRoot
  exact nodes_realize T a b φ Q NineModelParameters.encodeE
    (pairEval p a b inc) NineModelParameters.encodeE_len (NineModelParameters.evalE a b inc)
    (fun s => codes.left_eq.trans (fit.left_eq s).symm)
    (fun s => codes.right_eq.trans (fit.right_eq s).symm)
    (fun s z => (codes.action_eq z).trans (fit.action_eq s z).symm)
    fit.inverse D E hT

#print axioms normalizedInc_injective
#print axioms normalizedInc_proper
#print axioms normalizedCyclicCycle
#print axioms normalizedPairCycle
end NineAdapter

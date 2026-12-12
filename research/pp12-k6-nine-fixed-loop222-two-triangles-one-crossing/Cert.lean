import Lean
import Lean.Elab.Tactic.Omega
namespace PP12Adaptive
universe u v
variable {I : Type u} {Value : Type v}
def Requirement (D : I → Value → Prop) (R : I → I → Value → Value → Prop)
    (f : I → Value) : Prop :=
  (∀ i, D i (f i)) ∧ (∀ i j, i ≠ j → R i j (f i) (f j))

theorem emptyDomainReject (D : I → Value → Prop) (R : I → I → Value → Value → Prop)
    (a : I) (h : ∀ x, ¬ D a x) : ¬ ∃ f, Requirement D R f := by
  intro h0
  obtain ⟨f,hf⟩ := h0
  exact h (f a) (hf.1 a)

theorem zeroPairReject (D : I → Value → Prop) (R : I → I → Value → Value → Prop)
    {a b : I} (hd : a ≠ b)
    (h : ∀ x y, D a x → D b y → ¬ R a b x y) : ¬ ∃ f, Requirement D R f := by
  intro h0
  obtain ⟨f,hf⟩ := h0
  exact h (f a) (f b) (hf.1 a) (hf.1 b) (hf.2 a b hd)

theorem noTriangleReject (D : I → Value → Prop) (R : I → I → Value → Value → Prop)
    {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ¬ ∃ x y z, D a x ∧ D b y ∧ D c z ∧ R a b x y ∧ R a c x z ∧ R b c y z) :
    ¬ ∃ f, Requirement D R f := by
  intro h0
  obtain ⟨f,hf⟩ := h0
  exact h ⟨f a,f b,f c,hf.1 a,hf.1 b,hf.1 c,hf.2 a b hab,hf.2 a c hac,hf.2 b c hbc⟩

#print axioms PP12Adaptive.emptyDomainReject
#print axioms PP12Adaptive.zeroPairReject
#print axioms PP12Adaptive.noTriangleReject
end PP12Adaptive

namespace PP12CyclePhase
def bit (m i : Nat) : Nat := if m.testBit i then 1 else 0
def al (n m i : Nat) : Nat :=
 Nat.xor (Nat.xor (bit m i) (bit m ((i+1)%n))) 1
def check (n : Nat) : Bool :=
 (List.range (2^n)).all fun t =>
  ((List.range n).foldl (fun s i => Nat.xor s (al n t i)) 0)==n%2
set_option maxRecDepth 10000 in
theorem cycleParity : check 3=true ∧ check 6=true := by decide
theorem selectedArithmetic : 120+224+512+224+512+112+112+28+112+256+224+224+56+224=2940 ∧ 2940+2555=5495 := by decide
#print axioms PP12CyclePhase.cycleParity
theorem crossingCount (c : Nat) (bound : c ≤ 3) (pairing : (3-c)%2 = 0) :
    c = 1 ∨ c = 3 := by omega
#print axioms PP12CyclePhase.selectedArithmetic
#print axioms PP12CyclePhase.crossingCount
end PP12CyclePhase

namespace PP12Anchor
/-- A proposed triple of pairwise overlap permutations in the unsigned model
has to transport actual root anchor names coherently. `ac` must coincide
pointwise with the composite of `ab` and `bc`. -/
theorem anchorLinkCompose {A B C Label : Type}
    (aName : A → Label) (bName : B → Label) (cName : C → Label)
    (ab : A → B) (bc : B → C) (ac : A → C)
    (uniqueC : ∀ x y, cName x = cName y → x = y)
    (abNames : ∀ x, aName x = bName (ab x))
    (bcNames : ∀ y, bName y = cName (bc y))
    (acNames : ∀ x, aName x = cName (ac x)) :
    ∀ x, ac x = bc (ab x) := by
  intro x
  exact uniqueC _ _ ((acNames x).symm.trans ((abNames x).trans (bcNames (ab x))))

#print axioms anchorLinkCompose
end PP12Anchor

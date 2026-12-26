import Lean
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
theorem selectedArithmetic : 238+26=264 ∧ 5+2=7 := by decide
#print axioms PP12CyclePhase.cycleParity
#print axioms PP12CyclePhase.selectedArithmetic
end PP12CyclePhase

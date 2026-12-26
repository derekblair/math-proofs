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

namespace PP12ColorFixed
def cuts : List Nat := [0, 481, 3618, 4035, 12868, 13221, 15462, 15751, 21640, 21865, 23210, 23371, 26316, 26413, 26862, 26895, 26896, 26865, 26418, 26323, 23380, 23221, 21878, 21655, 15768, 15481, 13242, 12891, 4060, 3645, 510, 31]
def duplicates : List Nat := [1284, 2120, 3404, 8322, 9606, 10442, 11726, 16897, 18181, 19017, 20301, 25219, 26503, 27339, 28623]
theorem finiteMaskSeparation : duplicates.all (fun x => !cuts.contains x) = true := by decide
theorem censusArithmetic : 507+3182=3689 ∧ 4+22=26 ∧ 3689+8=3697 := by decide
#print axioms PP12ColorFixed.finiteMaskSeparation
#print axioms PP12ColorFixed.censusArithmetic
end PP12ColorFixed

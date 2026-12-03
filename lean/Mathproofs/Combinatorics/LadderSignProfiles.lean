import Mathlib

/-! Exhaustive sign constraints for a four-square ladder. These are formal
identities over any additive group, not random finite-field tests. -/
namespace Mathproofs.LadderSignProfiles

def oddTriple (a b c : Bool) : Bool := (a != b) != c

def allowed {A : Type*} [AddCommGroup A]
    (s0 s1 s2 s3 : Bool) (a b c d : A) : Prop :=
  match s0, s1, s2, s3 with
  | false, false, false, true => d = 0 ∧ b + c = 0
  | false, true, true, false => b = 0 ∧ c = 0
  | false, true, true, true => b = 0 ∧ c = 0 ∧ d = 0
  | true, false, false, false => a = 0 ∧ b + c = 0
  | true, false, false, true => a = 0 ∧ d = 0 ∧ b + c = 0
  | true, true, true, false => a = 0 ∧ b = 0 ∧ c = 0
  | _, _, _, _ => a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

theorem preferred_intervals_force_profiles {A : Type*} [AddCommGroup A]
    (s0 s1 s2 s3 : Bool) (a b c d : A)
    (hasSign : (s0 || s1 || s2 || s3) = true)
    (h0 : s0 = true → a = 0)
    (h1 : s1 = true → b = 0)
    (h2 : s2 = true → c = 0)
    (h3 : s3 = true → d = 0)
    (h4 : oddTriple s0 s1 s2 = true → a + b + c = 0)
    (h5 : oddTriple s1 s2 s3 = true → b + c + d = 0)
    (h6 : (s1 != s2) = true → b + c = 0) :
    allowed s0 s1 s2 s3 a b c d := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3
  · simp at hasSign
  · change d = 0 ∧ b + c = 0
    have e3 : d = 0 := h3 rfl
    have e5 : b + c + d = 0 := h5 rfl
    have z0 := e3
    have z1 : b + c = 0 := by
      calc
        b + c = -(d) + (b + c + d) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) (congrArg (fun x : A => -x) e3) e5)
    exact ⟨z0, z1⟩
  · change a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    have e2 : c = 0 := h2 rfl
    have e4 : a + b + c = 0 := h4 rfl
    have e5 : b + c + d = 0 := h5 rfl
    have e6 : b + c = 0 := h6 rfl
    have z0 : a = 0 := by
      calc
        a = (a + b + c) + -(b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) e4 (congrArg (fun x : A => -x) e6))
    have z1 : b = 0 := by
      calc
        b = -(c) + (b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) (congrArg (fun x : A => -x) e2) e6)
    have z2 := e2
    have z3 : d = 0 := by
      calc
        d = (b + c + d) + -(b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) e5 (congrArg (fun x : A => -x) e6))
    exact ⟨z0, z1, z2, z3⟩
  · change a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    have e2 : c = 0 := h2 rfl
    have e3 : d = 0 := h3 rfl
    have e4 : a + b + c = 0 := h4 rfl
    have e6 : b + c = 0 := h6 rfl
    have z0 : a = 0 := by
      calc
        a = (a + b + c) + -(b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) e4 (congrArg (fun x : A => -x) e6))
    have z1 : b = 0 := by
      calc
        b = -(c) + (b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) (congrArg (fun x : A => -x) e2) e6)
    have z2 := e2
    have z3 := e3
    exact ⟨z0, z1, z2, z3⟩
  · change a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    have e1 : b = 0 := h1 rfl
    have e4 : a + b + c = 0 := h4 rfl
    have e5 : b + c + d = 0 := h5 rfl
    have e6 : b + c = 0 := h6 rfl
    have z0 : a = 0 := by
      calc
        a = (a + b + c) + -(b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) e4 (congrArg (fun x : A => -x) e6))
    have z1 := e1
    have z2 : c = 0 := by
      calc
        c = -(b) + (b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) (congrArg (fun x : A => -x) e1) e6)
    have z3 : d = 0 := by
      calc
        d = (b + c + d) + -(b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) e5 (congrArg (fun x : A => -x) e6))
    exact ⟨z0, z1, z2, z3⟩
  · change a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    have e1 : b = 0 := h1 rfl
    have e3 : d = 0 := h3 rfl
    have e4 : a + b + c = 0 := h4 rfl
    have e6 : b + c = 0 := h6 rfl
    have z0 : a = 0 := by
      calc
        a = (a + b + c) + -(b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) e4 (congrArg (fun x : A => -x) e6))
    have z1 := e1
    have z2 : c = 0 := by
      calc
        c = -(b) + (b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) (congrArg (fun x : A => -x) e1) e6)
    have z3 := e3
    exact ⟨z0, z1, z2, z3⟩
  · change b = 0 ∧ c = 0
    have e1 : b = 0 := h1 rfl
    have e2 : c = 0 := h2 rfl
    have z0 := e1
    have z1 := e2
    exact ⟨z0, z1⟩
  · change b = 0 ∧ c = 0 ∧ d = 0
    have e1 : b = 0 := h1 rfl
    have e2 : c = 0 := h2 rfl
    have e3 : d = 0 := h3 rfl
    have e5 : b + c + d = 0 := h5 rfl
    have z0 := e1
    have z1 := e2
    have z2 := e3
    exact ⟨z0, z1, z2⟩
  · change a = 0 ∧ b + c = 0
    have e0 : a = 0 := h0 rfl
    have e4 : a + b + c = 0 := h4 rfl
    have z0 := e0
    have z1 : b + c = 0 := by
      calc
        b + c = -(a) + (a + b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) (congrArg (fun x : A => -x) e0) e4)
    exact ⟨z0, z1⟩
  · change a = 0 ∧ d = 0 ∧ b + c = 0
    have e0 : a = 0 := h0 rfl
    have e3 : d = 0 := h3 rfl
    have e4 : a + b + c = 0 := h4 rfl
    have e5 : b + c + d = 0 := h5 rfl
    have z0 := e0
    have z1 := e3
    have z2 : b + c = 0 := by
      calc
        b + c = -(a) + (a + b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) (congrArg (fun x : A => -x) e0) e4)
    exact ⟨z0, z1, z2⟩
  · change a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    have e0 : a = 0 := h0 rfl
    have e2 : c = 0 := h2 rfl
    have e5 : b + c + d = 0 := h5 rfl
    have e6 : b + c = 0 := h6 rfl
    have z0 := e0
    have z1 : b = 0 := by
      calc
        b = -(c) + (b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) (congrArg (fun x : A => -x) e2) e6)
    have z2 := e2
    have z3 : d = 0 := by
      calc
        d = (b + c + d) + -(b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) e5 (congrArg (fun x : A => -x) e6))
    exact ⟨z0, z1, z2, z3⟩
  · change a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    have e0 : a = 0 := h0 rfl
    have e2 : c = 0 := h2 rfl
    have e3 : d = 0 := h3 rfl
    have e6 : b + c = 0 := h6 rfl
    have z0 := e0
    have z1 : b = 0 := by
      calc
        b = -(c) + (b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) (congrArg (fun x : A => -x) e2) e6)
    have z2 := e2
    have z3 := e3
    exact ⟨z0, z1, z2, z3⟩
  · change a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    have e0 : a = 0 := h0 rfl
    have e1 : b = 0 := h1 rfl
    have e5 : b + c + d = 0 := h5 rfl
    have e6 : b + c = 0 := h6 rfl
    have z0 := e0
    have z1 := e1
    have z2 : c = 0 := by
      calc
        c = -(b) + (b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) (congrArg (fun x : A => -x) e1) e6)
    have z3 : d = 0 := by
      calc
        d = (b + c + d) + -(b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) e5 (congrArg (fun x : A => -x) e6))
    exact ⟨z0, z1, z2, z3⟩
  · change a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    have e0 : a = 0 := h0 rfl
    have e1 : b = 0 := h1 rfl
    have e3 : d = 0 := h3 rfl
    have e6 : b + c = 0 := h6 rfl
    have z0 := e0
    have z1 := e1
    have z2 : c = 0 := by
      calc
        c = -(b) + (b + c) := by abel
        _ = 0 := by simpa only [neg_zero, zero_add, add_zero] using (congrArg₂ (fun x y : A => x + y) (congrArg (fun x : A => -x) e1) e6)
    have z3 := e3
    exact ⟨z0, z1, z2, z3⟩
  · change a = 0 ∧ b = 0 ∧ c = 0
    have e0 : a = 0 := h0 rfl
    have e1 : b = 0 := h1 rfl
    have e2 : c = 0 := h2 rfl
    have e4 : a + b + c = 0 := h4 rfl
    have z0 := e0
    have z1 := e1
    have z2 := e2
    exact ⟨z0, z1, z2⟩
  · change a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    have e0 : a = 0 := h0 rfl
    have e1 : b = 0 := h1 rfl
    have e2 : c = 0 := h2 rfl
    have e3 : d = 0 := h3 rfl
    have e4 : a + b + c = 0 := h4 rfl
    have e5 : b + c + d = 0 := h5 rfl
    have z0 := e0
    have z1 := e1
    have z2 := e2
    have z3 := e3
    exact ⟨z0, z1, z2, z3⟩

#print axioms preferred_intervals_force_profiles

end Mathproofs.LadderSignProfiles

import Init.Omega
namespace PhysicalFrontier

def optimum (u : Nat) : Nat :=
  if u < 76 then 217 else
  if u ≤ 80 then 216 else
  if u ≤ 91 then 456 - 3*u else
  if u ≤ 151 then (457-u)/2 else 152

/-- Capsule lower bounds after summing the pair budgets over the
subthreshold domains. The inputs in each branch isolate the independent
cover-counting implications from graph or cryptographic semantics. -/
theorem envelope (u m h : Nat)
    (h4 : h ≤ 4)
    (h0 : h = 0 → 76 ≤ u ∧ 152 ≤ m ∧ 456 ≤ 2*m+u ∧ 456 ≤ m+3*u)
    (h1 : h = 1 → 76 ≤ u ∧ 184 ≤ m ∧ 298 ≤ m+u)
    (h2 : h = 2 → 76 ≤ u ∧ 216 ≤ m)
    (h3 : h = 3 → 70 ≤ u ∧ 217 ≤ m)
    (h4' : h = 4 → 70 ≤ u ∧ 280 ≤ m) :
    70 ≤ u ∧ optimum u ≤ m := by
  have hs : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
  rcases hs with h | h | h | h | h
  · obtain ⟨hu,h₁,h₂,h₃⟩ := h0 h
    unfold optimum
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  · obtain ⟨hu,h₁,h₂⟩ := h1 h
    unfold optimum
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  · obtain ⟨hu,h₁⟩ := h2 h
    unfold optimum
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  · obtain ⟨hu,h₁⟩ := h3 h
    unfold optimum
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  · obtain ⟨hu,h₁⟩ := h4' h
    unfold optimum
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega

theorem occupancy (s : Nat) (one : 1 ≤ s) (four : s ≤ 4) :
    s ≤ s*(s-1)/2+1 ∧ 2*s ≤ s*(s-1)/2+3 ∧
      3*s ≤ s*(s-1)/2+6 := by
  have hs : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases hs with rfl | rfl | rfl | rfl <;> decide

#print axioms envelope
#print axioms occupancy
end PhysicalFrontier

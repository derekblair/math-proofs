
namespace AgrawalIV1

def finiteSharpRouteCheck3 (L N : ℕ) (m : ℕ → ℕ) (l e : ℕ) : List ℕ → Bool
  | [] => decide (l=e)
  | u::xs => decide (l<u ∧ u≤finiteSharpCap L N) &&
      finiteIntervalCheck3 N l u m && finiteSharpRouteCheck3 L N m u e xs

theorem finiteSharpRouteCheck3_eq (L N : ℕ) (m : ℕ → ℕ) (l e : ℕ) (p : List ℕ) :
    finiteSharpRouteCheck3 L N m l e p = finiteSharpRouteCheck L N m l e p := by
  induction p generalizing l with
  | nil => rfl
  | cons u p ih => simp only [finiteSharpRouteCheck3,finiteSharpRouteCheck,ih,finiteIntervalCheck3_eq L]

theorem finiteSharpSlabs_none (L : ℕ) :
    ∀ x y, (x,y) ∈ finiteSlabPairs L [] → finiteSharpSlabOK x y := by
  simp [finiteSlabPairs]

theorem finiteSharpSlabs_cons {L N : ℕ} {Ns : List ℕ}
    (h₀ : finiteSharpSlabOK L N)
    (h₁ : ∀ x y, (x,y) ∈ finiteSlabPairs (N+1) Ns → finiteSharpSlabOK x y) :
    ∀ x y, (x,y) ∈ finiteSlabPairs L (N::Ns) → finiteSharpSlabOK x y := by
  intro x y h
  simp only [finiteSlabPairs,List.mem_cons] at h
  rcases h with h | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact h₀
  · exact h₁ x y h

#print axioms finiteSharpRouteCheck3_eq
#print axioms finiteSharpSlabs_cons
end AgrawalIV1

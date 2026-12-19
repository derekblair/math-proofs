import Mathlib

namespace TreedepthPrimeQueries

/-- A positive factorial scale whose arguments are below p does not
alter whether a labelled extension count vanishes modulo p. -/
theorem replacement_residue_iff {p : ℕ} (prime : p.Prime)
    (m : List ℕ) (bound : ∀ a ∈ m, a < p)
    (before after : ℕ) (eq : after = before * (m.map Nat.factorial).prod) :
    (after : ZMod p) ≠ 0 ↔ (before : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨prime⟩
  have aux : ∀ xs : List ℕ, (∀ a ∈ xs, a < p) →
      ((xs.map Nat.factorial).prod : ZMod p) ≠ 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons a t ih =>
      intro hb
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      apply mul_ne_zero
      · intro h
        exact (not_le_of_gt (hb a List.mem_cons_self))
          ((prime.dvd_factorial).mp ((ZMod.natCast_eq_zero_iff a.factorial p).mp h))
      · exact ih (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
  have hscale := aux m bound
  rw [eq, Nat.cast_mul, mul_ne_zero_iff]
  exact ⟨And.left, fun h => ⟨h,hscale⟩⟩

/-- The entire deterministic list of oracle queries answers exactly the
same existential residue test after equal-size chain compression. The
source reduction's correctness is a premise, not assumed inside the
graph or counting lemmas. -/
theorem transfer_prime_queries_iff {X : Type*} (primes : Finset ℕ)
    (hardYes : X → Prop) (before after : X → ℕ → ℕ)
    (m : X → ℕ → List ℕ)
    (hp : ∀ p ∈ primes, p.Prime)
    (bounds : ∀ x p, p ∈ primes → ∀ a ∈ m x p, a < p)
    (same_words : ∀ x p, p ∈ primes → after x p = before x p*((m x p).map Nat.factorial).prod)
    (source : ∀ x, hardYes x ↔ ∃ p ∈ primes, (before x p : ZMod p) ≠ 0) :
    ∀ x, hardYes x ↔ ∃ p ∈ primes, (after x p : ZMod p) ≠ 0 := by
  intro x
  rw [source x]
  constructor
  · rintro ⟨p,hp',hn⟩
    exact ⟨p,hp', (replacement_residue_iff (hp p hp') (m x p)
      (bounds x p hp') _ _ (same_words x p hp')).mpr hn⟩
  · rintro ⟨p,hp',hn⟩
    exact ⟨p,hp', (replacement_residue_iff (hp p hp') (m x p)
      (bounds x p hp') _ _ (same_words x p hp')).mp hn⟩

#print axioms replacement_residue_iff
#print axioms transfer_prime_queries_iff
end TreedepthPrimeQueries

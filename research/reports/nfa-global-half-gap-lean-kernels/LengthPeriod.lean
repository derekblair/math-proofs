import Mathlib

namespace GlobalGapPeriod
open Function

/-- A common eventually periodic value sequence from one finite-state orbit. -/
theorem exists_periodic_tail {S : Type*} [Finite S] (g : S → S) (s : S) :
    ∃ l p : ℕ, 0 < p ∧ ∀ n ≥ l, g^[n+p] s = g^[n] s := by
  obtain ⟨a,b,hab,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => g^[n] s)
  wlog hn : a < b generalizing a b
  · exact this b a hab.symm heq.symm (by omega)
  refine ⟨a,b-a,by omega,?_⟩
  intro n hna
  have h₀ : a+(b-a)=b := by omega
  have h₁ : n+(b-a)=(n-a)+(a+(b-a)) := by omega
  have h₂ : n=(n-a)+a := by omega
  nth_rewrite 1 [h₁]
  rw [iterate_add_apply, h₀, ← heq, ← iterate_add_apply, ← h₂]

/-- Periodic steps identify every two sufficiently late lengths in
the same residue, not just consecutive periods. -/
theorem same_residue {S : Type*} (u : ℕ → S) (l p : ℕ)
    (h : ∀ n ≥ l, u (n+p)=u n) (a b : ℕ)
    (ha : l ≤ a) (hb : l ≤ b) (hab : a ≡ b [MOD p]) :
    u a=u b := by
  wlog horder : a ≤ b generalizing a b
  · exact (this b a hb ha hab.symm (by omega)).symm
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' horder).mp hab
  have H : b=a+k*p := by
    have H0 := Nat.sub_add_cancel horder
    rw [hk] at H0
    simpa [Nat.add_comm, Nat.mul_comm] using H0.symm
  have steps : ∀ t : ℕ, u (a+t*p)=u a := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_mul, one_mul, ← Nat.add_assoc, h _ (le_trans ha (Nat.le_add_right _ _))]
      exact ih
  rw [H, steps]

section
set_option linter.unusedSectionVars false
variable {M : Type*} [Monoid M] [Fintype M] [DecidableEq M]

def step (letters S : Finset M) : Finset M :=
  letters.biUnion (fun a => S.image (fun b => a*b))

def reach (letters : Finset M) : ℕ → Finset M
  | 0 => {1}
  | n+1 => step letters (reach letters n)

theorem reach_iff (letters : Finset M) (n : ℕ) (m : M) :
    m ∈ reach letters n ↔
      ∃ w : List M, w.length=n ∧ (∀ a ∈ w, a ∈ letters) ∧ w.prod=m := by
  induction n generalizing m with
  | zero => simp [reach, eq_comm]
  | succ n ih =>
    simp only [reach, step, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨a,ha,b,hb,h⟩
      obtain ⟨w,hw,hw',rfl⟩ := (ih b).1 hb
      exact ⟨a::w, by simpa, by simpa using And.intro ha hw', by simpa using h⟩
    · rintro ⟨w,hw,hw',h⟩
      cases w with
      | nil => simp at hw
      | cons a w =>
        simp only [List.length_cons, Nat.succ.injEq] at hw
        have ha := hw' a (by simp)
        have hw'' : ∀ x ∈ w, x ∈ letters := by
          intro x hx
          exact hw' x (by simp [hx])
        exact ⟨a,ha,w.prod,(ih _).2 ⟨w,hw,hw'',rfl⟩, by simpa using h⟩

theorem reach_iterate (letters : Finset M) (n : ℕ) :
    reach letters n=(step letters)^[n] {1} := by
  induction n with
  | zero => rfl
  | succ n ih => rw [reach, ih, iterate_succ_apply']

/-- One common period and threshold for all products of a given length. -/
theorem reach_eventual_period (letters : Finset M) :
    ∃ l p : ℕ, 0 < p ∧
      ∀ a b : ℕ, l≤a → l≤b → a ≡ b [MOD p] → reach letters a=reach letters b := by
  obtain ⟨l,p,hp,h⟩ := exists_periodic_tail (step letters) ({1} : Finset M)
  refine ⟨l,p,hp,?_⟩
  intro a b ha hb hx
  rw [reach_iterate,reach_iterate]
  exact same_residue (fun n => (step letters)^[n] ({1} : Finset M)) l p h a b ha hb hx

end

#print axioms reach_iff
#print axioms reach_eventual_period
#print axioms exists_periodic_tail
#print axioms same_residue
end GlobalGapPeriod

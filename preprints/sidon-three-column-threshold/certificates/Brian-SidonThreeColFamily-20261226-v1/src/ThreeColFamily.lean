import ThreeColSet
namespace ThreeCol

theorem explicit_family (q : ℕ) (hq : 14≤q) :
    ∃ A : Finset ℤ, A.card=3*q ∧
      (∀ a ∈ A, 0≤a ∧ a≤9*(q:ℤ)+6*((q:ℤ)%3)-1) ∧
      (∀ a ∈ A, ∀ c ∈ A, ∀ a' ∈ A, ∀ c' ∈ A,
        a+(q:ℤ)*c=a'+(q:ℤ)*c' → a=a' ∧ c=c') := by
  let b : ℤ := 3*(q:ℤ)+3*((q:ℤ)%3)+1
  have hqi : (14:ℤ)≤(q:ℤ) := by exact_mod_cast hq
  have hb : 0<b := by dsimp [b]; omega
  have hc : b%3=1 ∨ b%3=2 := by dsimp [b]; omega
  have hs : 3*((q:ℤ)*(q:ℤ)-1)<b*((q:ℤ)-(q:ℤ)%3) := by
    have hr : (q:ℤ)%3=0 ∨ (q:ℤ)%3=1 ∨ (q:ℤ)%3=2 := by omega
    rcases hr with hr|hr|hr <;> dsimp [b] <;> rw [hr] <;> nlinarith
  obtain ⟨A,hA,hB,hC⟩ := threeColumn_exists q b (by omega) hb hc hs
  refine ⟨A,hA,?_,hC⟩
  intro a ha
  have h := hB a ha
  refine ⟨h.1,?_⟩
  have he : 3*((q:ℤ)-1)+2*b=9*(q:ℤ)+6*((q:ℤ)%3)-1 := by dsimp [b]; ring
  exact he ▸ h.2
end ThreeCol
#print axioms ThreeCol.explicit_family

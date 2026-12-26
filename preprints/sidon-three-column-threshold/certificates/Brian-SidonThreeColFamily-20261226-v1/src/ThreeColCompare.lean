import ThreeColFamily
namespace ThreeCol

def residue (q t : ℕ) (p : Fin 3 × Fin 3) : ℕ :=
  (p.1.val+q*p.2.val)%t

theorem residue_min (q t : ℕ) (ht : 0<t)
    (hinj : Function.Injective (residue q t)) : 9≤t := by
  let f : Fin 3 × Fin 3 → Fin t :=
    fun p => ⟨residue q t p,Nat.mod_lt _ ht⟩
  have hf : Function.Injective f := by
    intro a b h
    exact hinj (congrArg Fin.val h)
  have h := Fintype.card_le_of_injective f hf
  simpa using h

theorem finite_nine : ∀ q : Fin 9,
    (∀ a b : Fin 3 × Fin 3, residue q.val 9 a = residue q.val 9 b → a=b) →
    q.val=3 ∨ q.val=6 := by decide

theorem nine_only (q : ℕ) (hinj : Function.Injective (residue q 9)) :
    q%9=3 ∨ q%9=6 := by
  let r : Fin 9 := ⟨q%9,Nat.mod_lt _ (by decide)⟩
  apply finite_nine r
  intro a b h
  apply hinj
  unfold residue at *
  have hm (p : Fin 3 × Fin 3) :
      (p.1.val+q*p.2.val)%9=(p.1.val+(q%9)*p.2.val)%9 := by
    rw [Nat.add_mod, Nat.mul_mod q p.2.val]
    simp [Nat.add_mod,Nat.mul_mod]
  rw [hm a,hm b]
  exact h

theorem better_column (q t : ℕ) (hq : 20≤q) (ht : 0<t)
    (hbad : q%9≠3 ∧ q%9≠6)
    (hinj : Function.Injective (residue q t)) :
    ∃ A : Finset ℤ, A.card=3*q ∧
      (∀ a ∈ A, 0≤a ∧ a<(t:ℤ)*((q:ℤ)-1)+2) ∧
      (∀ a ∈ A, ∀ c ∈ A, ∀ a' ∈ A, ∀ c' ∈ A,
        a+(q:ℤ)*c=a'+(q:ℤ)*c' → a=a' ∧ c=c') := by
  have ht9 := residue_min q t ht hinj
  have ht10 : 10≤t := by
    by_contra h
    have he : t=9 := by omega
    subst t
    rcases nine_only q hinj with h|h
    · exact hbad.1 h
    · exact hbad.2 h
  obtain ⟨A,hA,hB,hC⟩ := explicit_family q (by omega)
  refine ⟨A,hA,?_,hC⟩
  intro a ha
  have h := hB a ha
  have hqi : (20:ℤ)≤(q:ℤ) := by exact_mod_cast hq
  have hti : (10:ℤ)≤(t:ℤ) := by exact_mod_cast ht10
  have hm := mul_le_mul_of_nonneg_right hti (show 0≤(q:ℤ)-1 by omega)
  have hr : (q:ℤ)%3≤2 := by omega
  refine ⟨h.1,?_⟩
  exact lt_of_lt_of_le (show a<10*((q:ℤ)-1)+2 by linarith [h.2]) (by simpa [add_comm] using add_le_add_right hm 2)
end ThreeCol
#print axioms ThreeCol.residue_min
#print axioms ThreeCol.finite_nine
#print axioms ThreeCol.nine_only
#print axioms ThreeCol.better_column

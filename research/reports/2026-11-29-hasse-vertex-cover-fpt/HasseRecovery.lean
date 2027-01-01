import HasseSolveBudget
import HasseReconstructionSize

/-! Exact integer normalization and readout. The divisibility
statement holds for every representation, including unreduced
cross-products of a Cramer numerator and denominator. -/
namespace HasseCounting
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMSquareSystem
open CoMoMActualStep

theorem restore {u v : ℤ} {x : ℕ} (hv : v ≠ 0) (h : (u : ℚ)/v = x) :
    v ∣ u ∧ (u/v).toNat = x := by
  have e : u = (x : ℤ)*v := by
    exact_mod_cast (div_eq_iff (show (v : ℚ) ≠ 0 by exact_mod_cast hv)).mp h
  rw [e,Int.mul_ediv_cancel _ hv,Int.toNat_natCast]
  exact ⟨dvd_mul_left _ _,rfl⟩

def Readout (a : ℚ) (b : ℕ) (x : ℕ) : Prop :=
  ∃ u v : ℤ, v ≠ 0 ∧ |u| ≤ (2 : ℤ)^b ∧ |v| ≤ (2 : ℤ)^b ∧
    a = (u : ℚ)/v ∧ v ∣ u ∧ (u/v).toNat = x

theorem readout {a : ℚ} {b x : ℕ} (h : Fraction a b) (e : a = x) : Readout a b x := by
  obtain ⟨u,v,d,p,q,z⟩ := h
  exact ⟨u,v,d,p,q,z,restore d (z.symm.trans e)⟩

theorem Ready.division {K : Type} [Fintype K] [DecidableEq K] {R M n r : ℕ}
    {D : K → Alphabet (r+1) → ℚ} {m : K → ℕ} {p : Alphabet (r+1) →₀ ℤ}
    (h : Ready R M n (r+1) D m p) (hk : Fintype.card K ≤ M)
    (s : ℕ) (hs : s+1 ≤ n) (i : Unknown (Alphabet r) K) :
    let A := squareSystemMatrix (inactiveD D) (fun k => (m k : ℚ))
    let rhs := activeRhs (I := Alphabet r) D m (fun j => p (Sum.inl j)) s (cells D m p s)
    let v := rhs ∘ squareIndexEquiv (Alphabet r) K
    ∃ x : ℕ, x < 2^bitBudget R M n ∧ cells D m p (s+1) i = x ∧
      Readout ((A.updateCol i v).det / A.det) (2*solveBudget R M n) x := by
  intro A rhs v
  obtain ⟨d,a,b,e⟩ := h.cramer hk s hs i
  obtain ⟨x,hx,f⟩ := h.stored (s+1) hs i
  refine ⟨x,hx,f,readout ?_ (e.trans f)⟩
  rw [div_eq_mul_inv,two_mul]
  exact b.mul (a.inv d)

theorem output_length (I : Input) :
    (encodeCount (count I)).length ≤ I.n*I.n+1 := by
  rw [encodeCount,List.length_map,Nat.digits_length_le_iff (by decide)]
  have h := (count_at_most_factorial I).trans (Nat.factorial_le_pow _)
  apply (h.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le I.n)).trans_lt
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem algebraic_output :
    Nat.Primrec rate ∧ Nat.Primrec reconstructionFactor ∧
    ∀ (I : Input) (k : ℕ), hasCoverAtMost I k →
      (algorithm I).value = (count I : ℚ) ∧
      (algorithm I).stages ≤ rate k*((encodeInput I).length+1)^2 ∧
      Readout (algorithm I).value (reconstructionFactor k*(I.n+1)^3) (count I) ∧
      (encodeCount (count I)).length ≤ I.n*I.n+1 := by
  refine ⟨rate_primitive,reconstruction_primitive,fun I k h => ?_⟩
  obtain ⟨e,b⟩ := counting_stages.2 I k h
  exact ⟨e,b,readout (reconstruction_size h) e,output_length I⟩

end HasseCounting

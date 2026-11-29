import CoMoMLocalSupport
import CoMoMSupportDescent

open scoped BigOperators

namespace CoMoMGlobalKernel

open CoMoMDuality CoMoMContraction CoMoMSectorMatrix CoMoMLocalSupport

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Kernel-zero oracle for every nonempty local shift sector. -/
def SectorKernel (D : κ → ι → ℚ) (m : κ → ℚ) (M : ℕ) : Prop :=
  ∀ (T : Finset ι), T.Nonempty → T.card ≤ M →
    ∀ H : κ → (T → ℕ) → ℚ,
      (∀ (r : T) (a : T → ℕ) (j : ℕ), deg a+j = M-T.card →
        (∑ k, m k * D k r *
          (∑ b ∈ layer (Finset.univ : Finset T) (M-T.card),
            shiftCoeff (fun i : T => D k i) b a j * H k b)) = 0) →
      ∀ k b, deg b = M-T.card → H k b = 0

theorem terminalZero
    (D : κ → ι → ℚ) (m : κ → ℚ) (f : κ → State ι) (M : ℕ)
    (ce : ∀ k a, deg a < M → f k a = ∑ r, D k r * f k (a+e r))
    (pc : ∀ a r, deg a < M → (∑ k, m k * D k r * f k (a+e r)) = 0)
    (hz : M = 0 → ∀ k, f k 0 = 0)
    (kernel : SectorKernel D m M) :
    ∀ k a, deg a = M → f k a = 0 := by
  classical
  have out := CoMoMSupportDescent.terminal_zero_of_support_oracle
    (A := κ × (ι → ℕ)) (fun x => deg x.2) (fun x => supp x.2) M
    (fun x => f x.1 x.2) ?_
  · intro k a h
    exact out (k,a) h
  intro T larger x hx hs
  rcases x with ⟨k,a⟩
  change deg a = M at hx
  change supp a = T at hs
  by_cases hne : T.Nonempty
  · have hone : ones T ≤ a := by rw [← hs]; exact onesLe a
    have hsplit : ones T + (a - ones T) = a := sub_addBase hone
    have hd := congrArg deg hsplit
    rw [deg_add, degOnes, hx] at hd
    have hT : T.card ≤ M := by omega
    let b : T → ℕ := crop T (a-ones T)
    have hbSupp : supp (a-ones T) ⊆ T := by
      rw [← hs]
      apply suppMono
      intro i
      exact Nat.sub_le _ _
    have heb : expand T b = a-ones T := expandCrop T _ hbSupp
    have hdb : deg b = M-T.card := by
      rw [← expandDeg T b, heb]
      omega
    let H : κ → (T → ℕ) → ℚ := fun l v => f l (ones T+expand T v) / (weight v : ℚ)
    have hrz : ∀ (r : T) (c : T → ℕ) (j : ℕ), deg c+j = M-T.card →
        (∑ l, m l * D l r *
          (∑ v ∈ layer (Finset.univ : Finset T) (M-T.card),
            shiftCoeff (fun i : T => D l i) v c j * H l v)) = 0 := by
      intro r c j hj
      exact localSectorShiftRow D m f M ce pc T hT c j hj
        (fun l v hv hv' => larger (l,v) hv hv') r
    have hh := kernel T hne hT H hrz k b hdb
    change f k (ones T+expand T b) / (weight b : ℚ) = 0 at hh
    rw [heb, hsplit] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (weightNonzero b)
  · have hT : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have ha : a = 0 := by
      ext i
      by_contra hn
      have hi : i ∈ supp a := by simpa [supp] using hn
      rw [hs, hT] at hi
      exact Finset.notMem_empty i hi
    have hM : M = 0 := by simpa [ha, deg] using hx.symm
    simpa [ha] using hz hM k

theorem kernelZero
    (D : κ → ι → ℚ) (m : κ → ℚ) (f : κ → State ι) (M : ℕ)
    (ce : ∀ k a, deg a < M → f k a = ∑ r, D k r * f k (a+e r))
    (pc : ∀ a r, deg a < M → (∑ k, m k * D k r * f k (a+e r)) = 0)
    (hz : M = 0 → ∀ k, f k 0 = 0)
    (kernel : SectorKernel D m M) :
    ∀ k a, deg a ≤ M → f k a = 0 := by
  intro k a ha
  let j := M-deg a
  have he : deg a+j = M := by dsimp [j]; omega
  rw [← contractCE (D k) (f k) M (ce k) j a he.le, contractExpansion]
  apply Finset.sum_eq_zero
  intro b hb
  have hd : deg b = j := (Finset.mem_piAntidiag.mp hb).1
  have hw : deg (a+b) = M := by rw [deg_add, hd, he]
  rw [terminalZero D m f M ce pc hz kernel k (a+b) hw, mul_zero]

/-- In CoMoM the truncation degree is the number of stations.  At degree
zero there are consequently no stations, so no extra base hypothesis. -/
theorem kernelZeroAtStationCard
    (D : κ → ι → ℚ) (m : κ → ℚ) (f : κ → State ι)
    (ce : ∀ k a, deg a < Fintype.card κ → f k a = ∑ r, D k r * f k (a+e r))
    (pc : ∀ a r, deg a < Fintype.card κ →
      (∑ k, m k * D k r * f k (a+e r)) = 0)
    (kernel : SectorKernel D m (Fintype.card κ)) :
    ∀ k a, deg a ≤ Fintype.card κ → f k a = 0 :=
  kernelZero D m f _ ce pc
    (fun h k => (Fintype.card_eq_zero_iff.mp h).elim k) kernel

end CoMoMGlobalKernel

#print axioms CoMoMGlobalKernel.terminalZero
#print axioms CoMoMGlobalKernel.kernelZero
#print axioms CoMoMGlobalKernel.kernelZeroAtStationCard

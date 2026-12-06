import DensitySensitiveUpper

namespace StrongCliqueWeighted

/-- The heavy-core nonedge term is paid at the half-K cutoff plus
one whenever the number of heavy roots is at most k. -/
theorem half_cutoff_pays_sparse_roots (K q l Δ b : ℕ)
    (hK : 4 ≤ K) (hq : q ≤ K+1) (hql : q+l=2*K+1)
    (hΔ : 7*K-K/2+1 ≤ Δ) (hb : b ≤ q.choose 2) :
    l*(6*K)+b+(if 2 ≤ q then 1 else 6) ≤ l*Δ := by
  have hL : K ≤ l := by omega
  by_cases hq2 : 2 ≤ q
  · have hB2 : b+1 ≤ l*((K+1)/2+1) := by
      have hQQ : q.choose 2 ≤ (K+1).choose 2 := Nat.choose_le_choose 2 hq
      have hBinom := int_two_choose_two (K+1)
      have hNat : 2*(K+1).choose 2 = (K+1)*K := by
        have hZ : 2*((K+1).choose 2 : ℤ) = ((K : ℤ)+1)*K := by
          push_cast at hBinom
          convert hBinom using 1 <;> ring
        exact_mod_cast hZ
      have hhalf : K+2 ≤ 2*((K+1)/2+1) := by omega
      have hmul := Nat.mul_le_mul_right K hhalf
      have he1 : (K+2)*K = (K+1)*K+K := by ring
      have he2 : (2*((K+1)/2+1))*K = 2*(K*((K+1)/2+1)) := by ring
      rw [he1,he2,←hNat] at hmul
      exact (show b+1 ≤ K*((K+1)/2+1) by omega).trans (Nat.mul_le_mul_right _ hL)
    have hd : 6*K+((K+1)/2+1) ≤ Δ := by omega
    have hm := Nat.mul_le_mul_left l hd
    rw [Nat.mul_add] at hm
    rw [if_pos hq2]
    omega
  · have hq1 : q ≤ 1 := by omega
    have hQ : q.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hl6 : 6 ≤ l := by omega
    have hd : 6*K+1 ≤ Δ := by omega
    have hm := Nat.mul_le_mul_left l hd
    rw [Nat.mul_add,Nat.mul_one] at hm
    rw [if_neg hq2]
    omega

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- The half-K cutoff plus one suffices in the few-heavy-root branch,
using the exact density-sensitive budget rather than dropping the core. -/
theorem sharp_gain_half_few_roots (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 5 ≤ k) (hcap : M.card ≤ 2*k-1)
    (hdg : 7*(k-1)-(k-1)/2+1 ≤ Δ)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M}) (hFew : A.card ≤ k)
    (hP : ∀ i, i ∈ A ↔ 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card)
    (hO : ∀ i, 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.partner i))).card →
      2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card) :
    H.edgeFinset.card+(2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  classical
  let I := A.image O.root
  let Z := freeVertices M
  let n := 2*k-1
  let q := A.card
  let l := n-q
  let b := (insideEdges Gᶜ.edgeFinset I).card
  have hIC : I.card = q := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hq : q ≤ k := hFew
  have hqn : q+l=n := by dsimp [l,n]; omega
  have hb : b ≤ q.choose 2 := by
    have h := inside_compl_add_inside G I
    rw [hIC] at h
    change b+(insideEdges G.edgeFinset I).card = q.choose 2 at h
    omega
  have hS := half_cutoff_pays_sparse_roots (k-1) q l Δ b (by omega)
    (by omega) (by dsimp [n] at hqn; omega) hdg hb
  have hN : 3*(n-1)=6*(k-1) := by dsimp [n]; omega
  apply density_sensitive_upper G H hHG M hM O A n Δ (by dsimp [n]; omega)
    hcap (by change 4 ≤ l; dsimp [l,n]; omega) hd
  · intro i hi
    exact (show 2 ≤ 2*k-2 by omega).trans ((hP i).mp hi)
  · intro i hi
    have hn1 := fun hx ↦ hi ((hP i).mpr hx)
    have hn2 := fun hx ↦ hn1 (hO i hx)
    change ¬ 2*k-2 ≤ (Z.filter (H.Adj (O.root i))).card at hn1
    change ¬ 2*k-2 ≤ (Z.filter (H.Adj (O.partner i))).card at hn2
    change (Z.filter (H.Adj (O.root i))).card ≤ n-2 ∧
      (Z.filter (H.Adj (O.partner i))).card ≤ n-2
    dsimp [n]
    omega
  · change l*(3*(n-1))+b+(if 2 ≤ q then 1 else 6) ≤ l*Δ
    rw [hN]
    exact hS

#print axioms half_cutoff_pays_sparse_roots
#print axioms sharp_gain_half_few_roots
end StrongCliqueWeighted

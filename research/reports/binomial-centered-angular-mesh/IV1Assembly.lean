
namespace BinomialAngularKL
open Real BigOperators

theorem tiltedSum_reflect {n : ℕ} (hn : 0<n) (p x : ℝ) :
    tiltedSum n p x = tiltedSum n (1-p) x := by
  unfold tiltedSum
  calc
    _ = ∑ k ∈ Finset.range (n+1), tiltedTerm n (1-p) x (n-k) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (tiltedTerm_reflect hn (by have := Finset.mem_range.mp hk; omega) p x).symm
    _ = _ := by simpa using Finset.sum_range_reflect (tiltedTerm n (1-p) x) (n+1)

/-- The case-split for the original two-sided conjecture. The inputs are
the analytic branches and one compact finite-sparse branch, all stated
in terms of the actual binomial tilted expectation. -/
theorem agrawal_IV1_assemble (B : ℕ)
    (largeTilt : ∀ {n : ℕ} {p x : ℝ}, 1≤n → 0≤p → p≤1 → 5/6≤x → x<1 →
      tiltedSum n p x ≤ 2/sqrt (1-x)-1)
    (normal : ∀ {n : ℕ} {p x : ℝ}, 0<n → 0<p → p<1 → 0≤x → x≤5/6 →
      400≤(n:ℝ)*p*(1-p) → tiltedSum n p x ≤ 2/sqrt (1-x)-1)
    (small : ∀ {n : ℕ} {p x : ℝ}, 0<n → 0<p → p<1 → 0≤x → x≤1/8 →
      tiltedSum n p (1/4) ≤ 2/sqrt (1-1/4)-1 →
      tiltedSum n p x ≤ 2/sqrt (1-x)-1)
    (sparseFinite : ∀ {n : ℕ} {p x : ℝ}, 0<n → n<B → 0<p → p≤1/2 →
      (n:ℝ)*p*(1-p)≤400 → 1/8≤x → x≤5/6 → tiltedSum n p x ≤ 2/sqrt (1-x)-1)
    (sparseLarge : ∀ {n : ℕ} {p x : ℝ}, 0<n → B≤n → 0<p → p≤1/2 →
      (n:ℝ)*p*(1-p)≤400 → 1/8≤x → x≤5/6 → tiltedSum n p x ≤ 2/sqrt (1-x)-1)
    {n : ℕ} {p x : ℝ} (hn : 1≤n) (hp : 0≤p) (hp1 : p≤1) (hx : 0≤x) (hx1 : x<1) :
    tiltedSum n p x ≤ 2/sqrt (1-x)-1 := by
  have hs : 1 ≤ 2/sqrt (1-x)-1 := by
    have hpos := sqrt_pos.2 (sub_pos.mpr hx1)
    have hle : sqrt (1-x)≤1 := by
      simpa only [sqrt_one] using sqrt_le_sqrt (show 1-x≤(1:ℝ) by linarith)
    have h : (2:ℝ) ≤ 2/sqrt (1-x) :=
      (le_div_iff₀ hpos).2 (by linarith)
    linarith
  rcases hp.eq_or_lt with hp | hp
  · rw [←hp,tiltedSum_zero]; exact hs
  rcases hp1.eq_or_lt with hp1 | hp1
  · rw [hp1,tiltedSum_one]; exact hs
  by_cases hxL : 5/6≤x
  · exact largeTilt hn hp.le hp1.le hxL hx1
  have hn' : 0<n := by omega
  by_cases hV : 400≤(n:ℝ)*p*(1-p)
  · exact normal hn' hp hp1 hx (le_of_not_ge hxL) hV
  have hmid (y : ℝ) (hy : 1/8≤y) (hy1 : y≤5/6) :
      tiltedSum n p y ≤ 2/sqrt (1-y)-1 := by
    have h (q : ℝ) (hq : 0<q) (hq1 : q≤1/2) (hv : (n:ℝ)*q*(1-q)≤400) :
        tiltedSum n q y ≤ 2/sqrt (1-y)-1 := by
      by_cases hB : n<B
      · exact sparseFinite hn' hB hq hq1 hv hy hy1
      · exact sparseLarge hn' (le_of_not_gt hB) hq hq1 hv hy hy1
    by_cases hp₂ : p≤1/2
    · exact h p hp hp₂ (le_of_not_ge hV)
    · rw [tiltedSum_reflect hn' p y]
      have he : (n:ℝ)*(1-p)*(1-(1-p))=(n:ℝ)*p*(1-p) := by ring
      exact h (1-p) (by linarith) (by linarith) (by rw [he]; exact le_of_not_ge hV)
  by_cases hxs : x≤1/8
  · exact small hn' hp hp1 hx hxs (hmid (1/4) (by norm_num) (by norm_num))
  · exact hmid x (le_of_not_ge hxs) (le_of_not_ge hxL)

#print axioms agrawal_IV1_assemble
end BinomialAngularKL

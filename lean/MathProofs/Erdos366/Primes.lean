import MathProofs.Erdos366.Residual

/-!
# A reducible primorial

At stage n the running product has precisely the primes at most n.
The next candidate is new exactly when it is coprime to the product.
-/

namespace Erdos366

def includePrime (s k : ℕ) : ℕ :=
  if Nat.gcd s k == 1 then s * k else s

def primorial : ℕ → ℕ
  | 0 => 1
  | n + 1 => includePrime (primorial n) (n + 1)

theorem primorial_eq (n : ℕ) : primorial n = primeProduct 0 n := by
  induction n with
  | zero => simp [primorial, primeProduct, primeRange]
  | succ n ih =>
    rw [primorial, ih, includePrime]
    by_cases hp : (n + 1).Prime
    · have hc : (primeProduct 0 n).gcd (n+1) = 1 := by
        rw [Nat.gcd_comm]
        exact hp.coprime_iff_not_dvd.mpr (by simp [dvd_primeProduct_iff hp])
      have he : primeRange 0 (n+1) = insert (n+1) (primeRange 0 n) := by
        ext p
        simp only [primeRange, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert]
        by_cases e : p = n+1
        · simp [e, hp]
        · simp [e, show p ≤ n + 1 ↔ p ≤ n by omega]
      rw [ite_eq_left (beq_iff_eq.mpr hc), primeProduct, primeProduct, he,
        Finset.prod_insert (by simp [primeRange]), mul_comm]
    · have he : primeRange 0 (n+1) = primeRange 0 n := by
        ext p
        simp only [primeRange, Finset.mem_filter, Finset.mem_Ioc]
        by_cases e : p = n+1
        · simp [e, hp]
        · simp [show p ≤ n + 1 ↔ p ≤ n by omega]
      unfold primeProduct
      rw [he]
      split
      · next hc =>
        by_cases hz : n = 0
        · simp [hz]
        obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd (show n+1 ≠ 1 by omega)
        have hle : p ≤ n := by
          have := Nat.le_of_dvd (Nat.succ_pos n) hd
          have : p ≠ n+1 := by rintro rfl; contradiction
          omega
        have hd' := (dvd_primeProduct_iff (L := 0) hp').mpr ⟨hp'.pos,hle⟩
        have hc' : (primeProduct 0 n).gcd (n+1) = 1 := beq_iff_eq.mp hc
        exact (hp'.not_dvd_one (hc' ▸ Nat.dvd_gcd hd' hd)).elim
      · rfl

theorem squarefree_iff_dvd {k b : ℕ} (hb : b ≤ k) :
    Squarefree b ↔ b ∣ primorial k := by
  rw [primorial_eq]
  refine ⟨fun hs => ?_, fun h => (primeProduct_squarefree 0 k).squarefree_of_dvd h⟩
  have hp := (primeProduct_squarefree 0 k).ne_zero
  apply (Nat.factorization_prime_le_iff_dvd hs.ne_zero hp).mp
  intro p h
  by_cases hd : p ∣ b
  · have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd).trans hb
    exact (hs.natFactorization_le_one p).trans
      (h.factorization_pos_of_dvd hp ((dvd_primeProduct_iff h).mpr ⟨h.pos, hle⟩))
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

/-- A shared small prime table for the bounded computations. -/
def primes2000 : ℕ := 289374641962945601852615669686352438557198389101635505921978687533534603184099103356713220245045689382193979028466556623300928386426868641265517885761774500699854169800840685305650571905326393891147443503522793860584071591452879655775734323993447280229950516208168456242859704539545043029470723016883062129865188983307445759944131787563777752236534042838736571825768147309875879568648761848492474692269075737993820510968847059797750137738579680583507041487685017149524627916063644375086068999495298981349776540320796738483271972712449573928869390146878678278551706732964746955815021418849063826580384371871911662113251288424597019051505811657455462629184223235168202635751562718522606516698622396025118884934399326179006093117580004591816199377853876305166538715269486496913965338299018641563718412655206993166415109405802877992948356769154670

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem primorial_2000 : primorial 2000 = primes2000 := by decide +kernel

end Erdos366

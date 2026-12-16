import MathProofs.Erdos366.Powers
import MathProofs.Erdos366.Scan
import MathProofs.Erdos366.Roots

/-!
# Excluding pure cubes through the full directional bound

If `x³-1` is squarefull, all primes except three must occur at least
twice in `x-1`. Absorbing an even power of three into the square gives
`x-1 = t v³ u²` with `t = 1` or `3`. We allow repetitions, so the small
remaining search needs no factorization of `u` or `v`.
-/

namespace Erdos366

namespace Cubes

/-- At `n = x-1` the quadratic factor loses at most one three. -/
private def quadratic (n : ℕ) : ℕ :=
  ((n + 1) ^ 2 + (n + 1) + 1) / n.gcd 3

private theorem reduce {x : ℕ} (hx : 2 ≤ x) (hf : Full 2 (x ^ 3 - 1)) :
    ∃ t v u : ℕ, (t = 1 ∨ t = 3) ∧ 0 < v ∧ 0 < u ∧
      x - 1 = t * v ^ 3 * u ^ 2 ∧ Full 2 (quadratic (x - 1)) := by
  have hs := ((full_cube_strip_iff hx).mp hf).1
  obtain ⟨r, a, b, ha, hb, _, h3a, h3b, he⟩ :=
    (full_strip_prime_iff Nat.prime_three (by omega)).mp hs
  have h3 : ¬3 ∣ a ^ 2 * b ^ 3 := fun h =>
    (Nat.prime_three.dvd_mul.mp h).elim
      (fun d => h3a (Nat.prime_three.dvd_of_dvd_pow d))
      (fun d => h3b (Nat.prime_three.dvd_of_dvd_pow d))
  have hg : (x - 1).gcd 3 = if 0 < r then 3 else 1 := by
    rw [he]
    split
    · next h => exact Nat.gcd_eq_right (dvd_mul_of_dvd_left (dvd_pow_self _ h.ne') _)
    · next h =>
      rw [show r = 0 by omega, pow_zero, one_mul]
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.gcd_eq_one
  refine ⟨3 ^ (r % 2), b, 3 ^ (r / 2) * a, ?_, hb, by positivity, ?_, ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]
  · have hp : 3 ^ r = 3 ^ (r % 2) * (3 ^ (r / 2)) ^ 2 := by
      rw [← pow_mul, ← pow_add, show r % 2 + r / 2 * 2 = r by omega]
    rw [he, hp]
    ring
  · rw [quadratic, hg, Nat.sub_add_cancel (by omega : 1 ≤ x)]
    exact ((full_cube_iff hx he h3).mp hf).2

private def limit := 999999999

private def row (P t lo hi v : ℕ) : Bool :=
  let a := t * v ^ 3
  scan (fun u => Nat.ble (u + 1) hi && inside 2 a limit u)
    (fun u => !accepts isPower P (quadratic (a * u ^ 2))) lo 15

private def band (P t lo hi : ℕ) : Bool :=
  let keep := inside 3 (t * lo ^ 2) limit
  !keep 1 || scan keep (row P t lo hi) 1 10

private theorem rejected {P t lo hi v u : ℕ} (h : band P t lo hi = true)
    (hv : 1 ≤ v) (hv' : v < 1000) (hu : lo ≤ u) (hu' : u < hi)
    (hu'' : u < 31623) (hn : t * v ^ 3 * u ^ 2 ≤ limit) :
    (!accepts isPower P (quadratic (t * v ^ 3 * u ^ 2))) = true := by
  have hkeep : inside 3 (t * lo ^ 2) limit v = true := by
    apply inside_iff.mpr
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)).trans hn
  have hfirst := inside_mono _ _ _ 1 v hv hkeep
  rw [band, Bool.or_eq_true] at h
  have hh := h.resolve_left (by simp [hfirst])
  have hr := (scan_iff (inside_mono _ _ _) hfirst _).mp hh v hv (by omega) hkeep
  let keep (a : ℕ) := Nat.ble (a + 1) hi && inside 2 (t * v ^ 3) limit a
  have hm (i j : ℕ) (hij : i ≤ j) (h : keep j = true) : keep i = true := by
    unfold keep at h ⊢
    rw [Bool.and_eq_true, Nat.ble_eq] at h ⊢
    exact ⟨by omega, inside_mono _ _ _ i j hij h.2⟩
  have hlast : keep u = true := by
    unfold keep
    rw [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨hu', inside_iff.mpr hn⟩
  exact (scan_iff hm (hm lo u hu hlast) 15).mp hr u hu (by omega) hlast

private theorem quadratic_test {n : ℕ} (hn : 0 < n) (hu : n ≤ limit) :
    accepts isPower (primorial 3982) (quadratic n) = true ↔ Full 2 (quadratic n) := by
  have hq : 0 < quadratic n := by
    apply Nat.div_pos
    · have := Nat.le_of_dvd (by decide : 0 < 3) (Nat.gcd_dvd_right n 3)
      omega
    · exact Nat.gcd_pos_of_pos_left _ hn
  have hb : quadratic n ≤ 3982 ^ 5 := by
    apply (Nat.div_le_self _ _).trans
    unfold limit at hu
    have := Nat.pow_le_pow_left (show n + 1 ≤ 10 ^ 9 by omega) 2
    omega
  exact accepts_iff (fun _ => isPower_iff) hq (hb.trans (by decide)) hb

private def Clear (lo hi : ℕ) : Prop :=
  ∀ t v u : ℕ, (t = 1 ∨ t = 3) → 0 < v → 0 < u → lo ≤ u → u < hi →
    t * v ^ 3 * u ^ 2 ≤ limit → ¬ Full 2 (quadratic (t * v ^ 3 * u ^ 2))

private theorem Clear.join {lo mid hi : ℕ} (l : Clear lo mid) (r : Clear mid hi) :
    Clear lo hi := by
  intro t v u ht hv hu hlo hhi
  rcases lt_or_ge u mid with h | h
  · exact l t v u ht hv hu hlo h
  · exact r t v u ht hv hu h hhi

private theorem coordinates {t v u : ℕ} (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hn : t * v ^ 3 * u ^ 2 ≤ limit) : v < 1000 ∧ u < 31623 := by
  have hv' : v ^ 3 ≤ limit := (Nat.le_mul_of_pos_left _ ht).trans
    ((Nat.le_mul_of_pos_right _ (by positivity : 0 < u ^ 2)).trans hn)
  have hu' : u ^ 2 ≤ limit := (Nat.le_mul_of_pos_left _ (by positivity)).trans hn
  exact ⟨(Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (hv'.trans_lt (by decide)),
    (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hu'.trans_lt (by decide))⟩

section Evaluation

set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false

private def table : ℕ :=
  0x62ecc19a599a3ba15500c392cb5bfb63175f803d50b6cfbba834b1ed6b83c8eb36048286444cbc0d1f9ec8b2e4ed4a30ee12c6cfe30c59cf5459c403ff5d1a44baba9e40e39db91b6ed9a719d7dffd2542f339707bcfc1bb8a8c7d95e1d41bcbd02e386e0b5e1b23bec4536fb3cdba736d0bca900bcff064d229e9d721be388af699be8f9c9880803270c293707953d1a7137cb609fb51ace4b3adb28e5fa741ea5b18c4fae036b4a8be5d98138365a91eb0b669da678e43f952fb5cbb35c922fd1bfc854c83a96ec4034254d35f86139cff63dd4e161c9061fbdf78c6d0e118dd8c2bc4558646711ff2d517fc6cd8e219b0a0aacde5c314189e8966093de2a76d293a43cf9d78761b039bbc147ba52eb81d15391bb56a0a98dc2327f1faa560ee7875ee3591d30105ad21308c6d4571ccf7c44d5ae25f59d2baf6371f2bbc8bce32040b2b986d86b0acaf7142a6ab40d1f98e6916c7a355b252b083093eef29c502e8407be87ec095387651bd581931bae76dff6230cb32a151043a640a56ee8b81b11c8c923824582fc32954132803ca662c3d852e4fbcf86fbaad92523d1538dea8cae93193b27366814a1b30c745f16f7db589a244e37e1a737f461e888a3abf2d0fedb0d7e8aa30aa2e7c33a509d4b8d5dd75eaa27e5d52a04834f75a6b7bff129c2d23506de27f1408a4fe374cf71d53bfdc8331f417e453a36bc6c6569a3ecbb075f0572ed6f8acfc8925c82a42d3bedd5af1e357d22be03f1c33c3f6a6a1f741aa5787e860928d3757f917473a38f02d0d0bf3a9f7b5ab9b20dd95558ebe3c1de00cecc6618f668baf0688d5680c3221436b265ed34b502ed914e9abd7d8d9f2e66a3cb4ad74f8e47b477f9fcb39c2199ade32509851f42fe8616f4f3f974e6e49155df8bfa89647f5788f21c52f5f80259027a77ea31f3614cbbbd1dd685f1a73efcd71163ad03952bb4f1639669ae0bb7072271bdfd5c0bb3f4f02

private theorem table_eq : primorial 3982 = table := by decide +kernel

private theorem interval {lo hi : ℕ}
    (h : (band table 1 lo hi && band table 3 lo hi) = true) : Clear lo hi := by
  rw [← table_eq, Bool.and_eq_true] at h
  intro t v u ht hv hu hlo hhi hn hf
  have ht' : 0 < t := by omega
  obtain ⟨hv', hu'⟩ := coordinates ht' hv hu hn
  have hband : band (primorial 3982) t lo hi = true := by
    rcases ht with rfl | rfl
    · exact h.1
    · exact h.2
  have hr := rejected hband hv hv' hlo hhi hu' hn
  have ha := (quadratic_test (by positivity) hn).mpr hf
  simp [ha] at hr

-- At most 9,511 generated triples per interval.
private theorem piece1 : Clear 1 17 := interval (by decide +kernel)
private theorem piece2 : Clear 17 81 := interval (by decide +kernel)
private theorem piece3 : Clear 81 229 := interval (by decide +kernel)
private theorem piece4 : Clear 229 500 := interval (by decide +kernel)
private theorem piece5 : Clear 500 940 := interval (by decide +kernel)
private theorem piece6 : Clear 940 1598 := interval (by decide +kernel)
private theorem piece7 : Clear 1598 2550 := interval (by decide +kernel)
private theorem piece8 : Clear 2550 3842 := interval (by decide +kernel)
private theorem piece9 : Clear 3842 5619 := interval (by decide +kernel)
private theorem piece10 : Clear 5619 8184 := interval (by decide +kernel)
private theorem piece11 : Clear 8184 11185 := interval (by decide +kernel)
private theorem piece12 : Clear 11185 15685 := interval (by decide +kernel)
private theorem piece13 : Clear 15685 22112 := interval (by decide +kernel)
private theorem piece14 : Clear 22112 31623 := interval (by decide +kernel)

private theorem all_clear : Clear 1 31623 :=
  (((piece1.join piece2).join (piece3.join piece4)).join
    ((piece5.join piece6).join piece7)).join
    (((piece8.join piece9).join (piece10.join piece11)).join
      ((piece12.join piece13).join piece14))

end Evaluation

end Cubes

/-- No perfect cube through `10^27`, other than 1, has a squarefull predecessor. -/
theorem cubes27 {x : ℕ} (hx : 2 ≤ x) (hu : x ≤ 10 ^ 9) : ¬ Full 2 (x ^ 3 - 1) := by
  intro h
  obtain ⟨t, v, a, ht, hv, ha, he, hq⟩ := Cubes.reduce hx h
  have hn : t * v ^ 3 * a ^ 2 ≤ Cubes.limit := by
    rw [← he]
    unfold Cubes.limit
    omega
  have hcoords := Cubes.coordinates (by omega : 0 < t) hv ha hn
  rw [he] at hq
  exact Cubes.all_clear t v a ht hv ha ha hcoords.2 hn hq

end Erdos366

import MathProofs.DyadicRank.StoredHitPrice

/-! Reuse the same address buffer across changing transform images.
A later column may have fewer hits than its predecessor. -/
noncomputable section
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (order hits active sample)
variable {I J : Type} [LinearOrder I] [Fintype I] [LinearOrder J]
variable {A b q stride c k : ℕ} {s : Bank}

def sweep (A b q stride c k : ℕ) (row : I → ℕ) (flag : J → I → Bool)
    (mem : J → Bank) : List J → Bank → List (I → ℕ) × Bank × ℕ
  | [], s => ([],s,0)
  | j::js, s =>
    let u := column A b q stride c k row (flag j) (mem j) s
    let v := sweep A b q stride c k row flag mem js u.2.1
    (u.1::v.1,v.2.1,u.2.2+v.2.2)

set_option maxHeartbeats 1200000 in
theorem sweep_spec [Fact q.Prime] (hq : q ≤ 2^b) (R : I → Finset J)
    (P : J → Matrix I I (ZMod q)) (row : I → ℕ) (flag : J → I → Bool) (mem : J → Bank)
    (hh : ∀ j i, flag j i = true ↔ j ∈ R i)
    (hm : ∀ j x, Image A b stride (row x) (mem j) (P j x) c (order I))
    (ha : 0 < A) (hc : c+Fintype.card I*stride < 2^A)
    (hk : k+Fintype.card I*A < 2^A) (hs : k+Fintype.card I*A ≤ s.size) (js : List J) :
    let z := sweep A b q stride c k row flag mem js s
    z.1 = js.map (fun j x => (sample R (P j) j x).val) ∧
      Window k (k+Fintype.card I*A) s z.2.1 ∧ z.2.2 = (js.map (charge A b R)).sum := by
  induction js generalizing s with
  | nil => exact ⟨rfl,Window.refl _ _ _,rfl⟩
  | cons j js ih =>
    obtain ⟨he,hw,ht⟩ := column_spec hq R j (P j) row (flag j) (hh j) (hm j) ha hc hk hs
    obtain ⟨hv,hx,hy⟩ := ih (hs.trans_eq hw.size.symm)
    exact ⟨congrArg₂ List.cons he hv,
      (hw.widen le_rfl (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Finset.card_le_univ (hits R j))) _)).trans hx,
      congrArg₂ Nat.add ht hy⟩

theorem sweep_bound [Fact q.Prime] (hq : q ≤ 2^b) (R : I → Finset J)
    (P : J → Matrix I I (ZMod q)) (row : I → ℕ) (flag : J → I → Bool) (mem : J → Bank)
    (hh : ∀ j i, flag j i = true ↔ j ∈ R i)
    (hm : ∀ j x, Image A b stride (row x) (mem j) (P j x) c (order I))
    (ha : 0 < A) (hc : c+Fintype.card I*stride < 2^A)
    (hk : k+Fintype.card I*A < 2^A) (hs : k+Fintype.card I*A ≤ s.size)
    (js : List J) (hn : js.Nodup) (he : js.toFinset = active R) :
    (sweep A b q stride c k row flag mem js s).2.2 ≤
      StoredPivot.scanFee (ZMod q) R * unitCost A b := by
  rw [(sweep_spec hq R P row flag mem hh hm ha hc hk hs js).2.2,
    ← List.sum_toFinset _ hn,he]
  exact charge_le (ZMod q) A b R

end DyadicRank.StoredHit

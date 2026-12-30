import MathProofs.DyadicRank.StoredHitScan

/-! Compare with elimination on the original support matrix. A miss
keeps the current image. A pivot pays for exactly one new image. -/
noncomputable section
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (order sample update)
variable {I J : Type} [LinearOrder I] [Fintype I] [LinearOrder J]
variable {A b q c k : ℕ} [Fact q.Prime] {m s : Bank}

set_option maxHeartbeats 2000000 in
theorem scan_spec (hq : q ≤ 2^b) (R : I → Finset J)
    (flag : J → I → Bool) (hh : ∀ j i, flag j i = true ↔ j ∈ R i)
    (ha : 0 < A) (hm : c+Fintype.card I*(Fintype.card I*b) ≤ m.size)
    (hc : c+Fintype.card I*(Fintype.card I*b) < 2^A)
    (hk : k+Fintype.card I*A < 2^A) (hs : k+Fintype.card I*A ≤ s.size)
    (js : List J) (P : Matrix I I (ZMod q)) (hp : Holds A b c P m) :
    let z := scan A b c k flag js P m s
    let d := Fintype.card I
    let w := StoredPivot.scan R js P
    z.1 = w ∧ Window c (c+d*(d*b)) m z.2.1 ∧ Window k (k+d*A) s z.2.2.1 ∧
      z.2.2.2 = (js.map (charge A b R)).sum + w.length*imageCost A b d := by
  induction js generalizing P m s with
  | nil => exact ⟨rfl,Window.refl _ _ _,Window.refl _ _ _,by simp [scan,StoredPivot.scan]⟩
  | cons j js ih =>
    let z := column A b q (Fintype.card I*b) c k (row b) (flag j) m s
    obtain ⟨he,hw,ht⟩ := column_spec hq R j P (row b) (flag j) (hh j) hp ha hc hk hs
    have hu : Window k (k+Fintype.card I*A) s z.2.1 :=
      hw.widen le_rfl (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Finset.card_le_univ (StoredPivot.hits R j))) _)
    have hz : z.2.2 = charge A b R j := ht
    dsimp only [scan,StoredPivot.scan]
    simp only [he,ZMod.natCast_zmod_val]
    unfold order
    cases e : (Finset.univ.sort (· ≤ ·)).find? (fun i => decide (sample R P j i ≠ 0)) with
    | none =>
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ih hm (hs.trans_eq hu.size.symm) P hp
      refine ⟨h₁,h₂,hu.trans h₃,?_⟩
      exact (congrArg₂ (fun a b : ℕ => a+b) hz h₄).trans (Nat.add_assoc _ _ _).symm
    | some i =>
      let u := fun x => P i x / sample R P j i
      let D := update P (sample R P j) u
      obtain ⟨hd,hi,hf⟩ := refresh_spec hq D hm hc
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (hm.trans_eq hi.size.symm) (hs.trans_eq hu.size.symm) D hd
      refine ⟨congrArg (List.cons _) h₁,hi.trans h₂,hu.trans h₃,?_⟩
      refine (congrArg₂ (fun a b : ℕ => a+b) (congrArg₂ (fun a b : ℕ => a+b) hz hf) h₄).trans ?_
      change _ = (charge A b R j + (js.map (charge A b R)).sum) +
        ((StoredPivot.scan R js D).length+1)*imageCost A b (Fintype.card I)
      ring

end DyadicRank.StoredHit

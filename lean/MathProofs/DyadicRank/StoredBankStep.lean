import MathProofs.DyadicRank.StoredBankPrice
import MathProofs.DyadicRank.StoredBankReload

/-! Read the sample from the two banks and test it on words. Only
the success branch decodes the matrix, normalizes and rewrites it. -/
noncomputable section
namespace DyadicRank.StoredBank
open StoredHit (Holds row column column_spec refresh_spec)
open StoredPivot (sample hits order update)
open StoredWord (digits tests)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I J : Type} [LinearOrder I] [Fintype I] [LinearOrder J]
variable {A b q c k : ℕ} [Fact q.Prime] {m s : Bank}

def probe (A b q c k : ℕ) (r : I → ℕ) (hit : Finset I) (m s : Bank) :=
  let z := column A b q (Fintype.card I*b) c k r (fun i => decide (i ∈ hit)) m s
  let a := Bits.pivotScan b (order I) z.1
  (a.1,z.1,z.2.1,z.2.2+a.2)

theorem probe_spec (hq : q ≤ 2^b) (R : I → Finset J) (j : J)
    {P : Matrix I I (ZMod q)} (hp : Holds A b c P m)
    (ha : 0 < A) (hc : c+Fintype.card I*(Fintype.card I*b) < 2^A)
    (hk : k+Fintype.card I*A < 2^A) (hs : k+Fintype.card I*A ≤ s.size) :
    let z := probe A b q c k (row b) (hits R j) m s
    z.1 = (order I).find? (fun i => decide (sample R P j i ≠ 0)) ∧
    z.2.1 = digits (sample R P j) ∧ Window k (k+Fintype.card I*A) s z.2.2.1 ∧
    z.2.2.2 ≤ tests R j * rate A b := by
  obtain ⟨he,hw,ht⟩ := column_spec hq R j P (row b) (fun i => decide (i ∈ hits R j))
    (by simp [hits]) hp ha hc hk hs
  change _ = digits (sample R P j) at he
  have hu := Bits.pivotScan_cost_le b (order I) (digits (sample R P j))
  rw [StoredPivot.order_length] at hu
  have hh := Finset.card_le_univ (hits R j)
  dsimp only [probe]
  rw [he,ht,StoredWord.find_eq hq]
  exact ⟨rfl,rfl,hw.widen le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right A hh) _),
    probe_le A b _ _ _ hh hu⟩

def pivot (A b q c : ℕ) (r u : I → ℕ) (m : Bank) (v : I → ℕ) (i : I) :=
  let p := reload A b r u m
  let z := StoredWord.advance b q p.1 v i
  let w := save A b q c z.1.2 m
  (z.1.1,w.1,p.2+z.2+w.2)

theorem pivot_spec (hq : q ≤ 2^b) {P : Matrix I I (ZMod q)} (hp : Holds A b c P m)
    (hm : c+Fintype.card I*(Fintype.card I*b) ≤ m.size)
    (hc : c+Fintype.card I*(Fintype.card I*b) < 2^A)
    (v : I → ZMod q) (i : I) (hi : v i ≠ 0) :
    let z := pivot A b q c (row b) (base b c) m (digits v) i
    let t := fun x => P i x / v i
    let d := Fintype.card I
    z.1 = digits t ∧ Holds A b c (update P v t) z.2.1 ∧
    Window c (c+d*(d*b)) m z.2.1 ∧ z.2.2 ≤ (d+2*d^2)*rate A b := by
  obtain ⟨he,hw,ht⟩ := refresh_spec hq (update P v (fun x => P i x / v i)) hm hc
  simp only [pivot,reload_spec hp,StoredWord.advance_spec hq P v i hi,save_spec,ht]
  exact ⟨trivial,he,hw,pivot_le A b _ (Fintype.card_pos_iff.mpr ⟨i⟩)⟩

end DyadicRank.StoredBank

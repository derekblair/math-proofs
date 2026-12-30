import MathProofs.DyadicRank.StoredHitPack
import MathProofs.DyadicRank.StoredHitRead
import MathProofs.DyadicRank.StoredPivotCharge

/-! One pass over the flags and one pass per output row over the
same packed words. No hit set or hit count is supplied to the reader. -/
noncomputable section
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (order order_length hits sample)
variable {I J : Type} {A b q off stride k c : ℕ} {m s : Bank}

def Image (A b stride off : ℕ) (m : Bank) (f : I → ZMod q) : ℕ → List I → Prop
  | _, [] => True
  | c, i::is => Cell A b off m c (f i) ∧ Image A b stride off m f (c+stride) is

theorem selected {xs : List I} {f : I → ZMod q} (hit : I → Bool)
    (hm : Image A b stride off m f c xs) :
    List.Forall₂ (Cell A b off m) (offsets stride hit xs c) ((xs.filter hit).map f) := by
  induction xs generalizing c with
  | nil => exact .nil
  | cons i is ih =>
    obtain ⟨hv,ht⟩ := hm
    cases e : hit i with
    | false =>
      simp only [offsets,e,Bool.false_eq_true,ite_false,
        List.filter_cons_of_neg (by simp [e] : ¬ hit i = true)]
      exact ih ht
    | true =>
      simp only [offsets,e,ite_true,List.filter_cons_of_pos e,List.map_cons]
      exact .cons hv (ih ht)

variable [LinearOrder I] [Fintype I] [LinearOrder J]

def column (A b q stride c k : ℕ) (row : I → ℕ) (hit : I → Bool) (m s : Bank) :=
  let z := emit A stride hit (order I) c k s
  let v := fun x => readRow A b q (row x) m z.1 z.2.1 k
  (fun x => (v x).1,z.1,z.2.2 + ∑ x, (v x).2)

def cost (A b d h : ℕ) := d*(A+1)+h*pushFee A+d*(h*readFee A b)

set_option maxHeartbeats 1000000 in
theorem column_spec [Fact q.Prime] (hq : q ≤ 2^b) (R : I → Finset J) (j : J)
    (P : Matrix I I (ZMod q)) (row : I → ℕ) (hit : I → Bool)
    (hh : ∀ i, hit i = true ↔ j ∈ R i)
    (hm : ∀ x, Image A b stride (row x) m (P x) c (order I)) (ha : 0 < A)
    (hc : c+Fintype.card I*stride < 2^A) (hk : k+Fintype.card I*A < 2^A)
    (hs : k+Fintype.card I*A ≤ s.size) :
    let z := column A b q stride c k row hit m s
    let h := (hits R j).card
    z.1 = (fun x => (sample R P j x).val) ∧ Window k (k+h*A) s z.2.1 ∧
      z.2.2 = cost A b (Fintype.card I) h := by
  let xs := (order I).filter hit
  have hn : xs.Nodup := (Finset.sort_nodup _ _).filter _
  have he : xs.toFinset = hits R j := by ext i; simp [xs,order,hits,hh]
  have hl : xs.length = (hits R j).card := by rw [← he,List.toFinset_card_of_nodup hn]
  rw [← order_length I] at hc hk hs
  obtain ⟨hw,hp,ht,hf⟩ := emit_spec hit (order I) ha hc hk hs
  have hv : k+(offsets stride hit (order I) c).length*A < 2^A := by
    rw [offsets_length]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (List.length_filter_le _ _)) _).trans_lt hk
  have hr (x : I) :
      readRow A b q (row x) m (emit A stride hit (order I) c k s).1 xs.length k =
        ((sample R P j x).val,(hits R j).card*readFee A b) := by
    have hu := readRow_spec hq hp hv (selected hit (hm x))
    change readRow _ _ _ _ _ _ (xs.map (P x)).length _ =
      ((xs.map (P x)).sum.val,(xs.map (P x)).length*readFee A b) at hu
    rw [List.length_map,← List.sum_toFinset _ hn,he] at hu
    exact hu.trans (by rw [hl]; rfl)
  change Window k (k+xs.length*A) s _ at hw
  rw [hl] at hw
  dsimp only [column]
  rw [ht,hf]
  unfold xs at hr hl
  simp only [hl] at hr
  simp only [hr,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,order_length,hl]
  exact ⟨trivial,hw,rfl⟩

end DyadicRank.StoredHit

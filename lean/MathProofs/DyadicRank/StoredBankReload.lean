import MathProofs.DyadicRank.StoredBankOffsets

/-! Only a successful pivot needs all d² words. The two address
vectors suffice to locate each word of the current image. -/
noncomputable section
namespace DyadicRank.StoredBank
open StoredPivot (order)
open StoredHit (Cell Image Holds row port cellFee refresh)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank load fetch fetch_probes)
variable {I : Type} {q A b c off stride : ℕ} {m : Bank}

theorem locate [DecidableEq I] {xs : List I} {f : I → ZMod q}
    (h : Image A b stride off m f c xs) (i : I) (hi : i ∈ xs) :
    Cell A b off m (c+xs.idxOf i*stride) (f i) := by
  induction xs generalizing c with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hh,ht⟩ := h
    by_cases e : j = i
    · subst j
      simpa using hh
    · have he : c+(j::js).idxOf i*stride = c+stride+js.idxOf i*stride := by
        simp only [List.idxOf_cons,beq_iff_eq,ite_eq_right e,Nat.succ_mul]
        omega
      rw [he]
      exact ih ht ((List.mem_cons.mp hi).resolve_left (Ne.symm e))

def get (A b c off : ℕ) (m : Bank) :=
  let a := Bits.adc A c off 0
  let z := fetch b a.1 m
  (z.1.val,port A z.2+a.2)

theorem get_spec {v : ZMod q} (h : Cell A b off m c v) :
    get A b c off m = (v.val,cellFee A b) := by
  obtain ⟨_,ha,hv⟩ := h
  have he := Bits.adc_spec A c off 0 (by omega) (by omega) (by decide)
  unfold load at hv
  simp only [get,he,Nat.add_zero,hv,fetch_probes,cellFee]

def save (A b q c : ℕ) (W : Matrix I I ℕ) [LinearOrder I] [Fintype I] (m : Bank) :=
  refresh A b c (Matrix.of fun i j => (W i j : ZMod q)) m

variable [LinearOrder I] [Fintype I]

theorem save_spec [NeZero q] (P : Matrix I I (ZMod q)) :
    save A b q c (Bits.words P) m = refresh A b c P m := by
  unfold save
  congr 1
  ext i j
  exact ZMod.natCast_zmod_val (P i j)

def reload (A b : ℕ) (r u : I → ℕ) (m : Bank) :=
  let z := fun i j => get A b (u j) (r i) m
  (Matrix.of fun i j => (z i j).1,∑ i, ∑ j, (z i j).2)

theorem reload_spec {P : Matrix I I (ZMod q)} (hp : Holds A b c P m) :
    reload A b (row b) (base b c) m =
      (Bits.words P,(Fintype.card I)^2 * cellFee A b) := by
  have he (i j : I) : get A b (base b c j) (row b i) m = ((P i j).val,cellFee A b) :=
    get_spec (locate (hp i) j (by simp [order]))
  simp only [reload,he,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,pow_two,mul_assoc]
  rfl

end DyadicRank.StoredBank

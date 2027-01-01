import MathProofs.DyadicRank.StoredRawRow

/-! Move from raw rows to a length-prefixed simple file. The input
cursor advances by the fetched length and the output cursor by the
compacted length. No table of offsets or blank scratch is assumed. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch)
open Lookup (Packed)
open Emit (Sent packed_cons packed_append serial)

def limit (dst w a v : ℕ) := dst+w*(a+2*v)

def run : ℕ → ℕ → ℕ → ℕ → Bank → Sent
  | 0, _, _, _, b => ⟨0,b,0⟩
  | a+1, src, dst, w, b =>
    let h := fetch w src b
    let u := row src dst w b h
    Emit.combine u (run a (src+w+w*h.1.val) (dst+w*u.count) w u.bank)

theorem fee_add (w a x y : ℕ) : fee w 1 x + fee w a y ≤ fee w (a+1) (x+y) := by
  have hx := Nat.mul_le_mul_right x (Nat.add_le_add_left (Nat.mul_le_mul_left 6
    (Batch.bits_mono (Nat.le_add_right x y))) 5)
  have hy := Nat.mul_le_mul_right y (Nat.add_le_add_left (Nat.mul_le_mul_left 6
    (Batch.bits_mono (Nat.le_add_left y x))) 5)
  unfold fee
  rw [← Nat.mul_add,Nat.mul_add _ x y]
  exact Nat.mul_le_mul_left w (by omega)

theorem room (dst w a v : ℕ) (js : List ℕ) :
    dst+w+w*js.length+w*js.length ≤ limit dst w (a+1) (js.length+v) ∧
    limit (dst+w*((clean js).length+1)) w a v ≤ limit dst w (a+1) (js.length+v) := by
  rw [show limit dst w (a+1) (js.length+v) =
    limit (dst+w+w*js.length+w*js.length) w a v by unfold limit; ring]
  have h := Nat.mul_le_mul_left w (clean_le js)
  unfold limit
  rw [Nat.mul_succ]
  omega

theorem output_end (N : Rows) (xs : List ℕ) (dst w : ℕ) :
    dst+w*(serial (compact N) xs).length ≤ limit dst w xs.length (volume N xs) := by
  rw [Emit.serial_length,limit]
  have := compact_volume N xs
  exact Nat.add_le_add_left (Nat.mul_le_mul_left w (by omega)) dst

variable {src dst w : ℕ} {b : Bank} {N : Rows} {xs : List ℕ}

set_option maxHeartbeats 800000 in
theorem run_spec (hp : Packed src w b (serial N xs)) (hd : src+w*(serial N xs).length ≤ dst)
    (hr : limit dst w xs.length (volume N xs) ≤ b.size) :
    let z := run xs.length src dst w b
    z.count = (serial (compact N) xs).length ∧ Packed dst w z.bank (serial (compact N) xs) ∧
      Window dst (limit dst w xs.length (volume N xs)) b z.bank ∧
      z.probes ≤ fee w xs.length (volume N xs) := by
  induction xs generalizing src dst b with
  | nil => exact ⟨rfl,by simp [serial,Packed],Window.refl ..,Nat.zero_le _⟩
  | cons x xs ih =>
    rw [serial] at hp
    obtain ⟨he,hs⟩ := packed_cons.mp hp
    obtain ⟨hx,ht⟩ := packed_append.mp hs
    rw [serial,List.length_cons,List.length_append,Nat.mul_succ,Nat.mul_add] at hd
    have hv : volume N (x :: xs) = (N x).length + volume N xs := by simp [volume]
    rw [List.length_cons,hv] at hr
    obtain ⟨h₁,h₂⟩ := room dst w xs.length (volume N xs) (N x)
    obtain ⟨hc,hu,hw,hf⟩ := row_spec (dst := dst) he hx (by omega) (h₁.trans hr)
    have ht' := ht.keep hw (.inl (by omega))
    obtain ⟨ec,eu,ew,ef⟩ := ih (dst := dst+w*((clean (N x)).length+1))
      ht' (by omega) (h₂.trans (hr.trans_eq hw.size.symm))
    have eq : serial (compact N) (x :: xs) =
        ((clean (N x)).length :: clean (N x)) ++ serial (compact N) xs := rfl
    simp only [List.length_cons,run,Emit.combine,he,hc,eq,List.length_append,hv]
    refine ⟨congrArg ((clean (N x)).length+1 + ·) ec,packed_append.mpr ⟨hu.keep ew (.inl le_rfl),eu⟩,
      (hw.widen le_rfl h₁).trans (ew.widen (Nat.le_add_right ..) h₂),?_⟩
    exact (Nat.add_le_add hf ef).trans (fee_add ..)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw

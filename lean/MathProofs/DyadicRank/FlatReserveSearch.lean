import MathProofs.DyadicRank.FlatReserveFind

/-! Fuel is one larger than the remaining number of directory cells.
The address of the excluded end also fits on sentinel termination. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth advance_spec before_spec)
open Arena (narrow narrow_ok)
open Slab (Bank fetch fetch_probes)
variable {A k m c : ℕ} {a : Pool m c} {b : Bank}

theorem Image.absFind_eq (h : Image k a b) (hs : stop k m c < 2^A)
    (t i : ℕ) (hi : i+t = m) :
    let r := search a t i
    absFind A m c b (t+1) (narrow A (k+i*cursorWidth c)) (narrow (cursorWidth m) i) =
      (narrow (cursorWidth m) r.1,r.2,vacancyFee A m (r.1-i) r.2) := by
  induction t generalizing i with
  | zero =>
    have e : i = m := hi
    subst i
    simp [absFind,search,before_spec,vacancyFee]
  | succ t ih =>
    have hf : i < m := by omega
    have hd := cell_end (cursorWidth c) hf
    have hu : k+i*cursorWidth c+cursorWidth c < 2^A := by unfold stop base at hs; omega
    have hv : i+1 < 2^cursorWidth m := (Nat.succ_le_of_lt hf).trans_lt (Packed.vertex_fit m)
    have hj := narrow_ok A (k+i*cursorWidth c) (by omega)
    have ha := narrow_ok (cursorWidth m) i (by omega)
    have hz := narrow_ok (cursorWidth c) 0 (by positivity)
    have hx := h.table.read (h.fits.addresses hf).1
    unfold Slab.load at hx
    have hy : (fetch (cursorWidth c) (i*cursorWidth c) a.table).1.val = a.len i := rfl
    rw [absFind,search]
    simp only [before_spec,ha,narrow_ok _ _ (Packed.vertex_fit m),hj,hz,hx,hy,
      fetch_probes,decide_eq_true_eq,ite_eq_left hf]
    by_cases he : a.len i = 0
    · simp [he,vacancyFee]
    · have hj' : k+i*cursorWidth c+cursorWidth c = k+(i+1)*cursorWidth c := by
        rw [Nat.succ_mul,Nat.add_assoc]
      simp only [ite_eq_left (Nat.pos_of_ne_zero he),ite_eq_right he,(advance_spec hu).1,
        (advance_spec hv).1,hj',ih (i+1) (by omega)]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      have hlo := (search_spec a t (i+1)).1
      have hl : (search a t (i+1)).1-i = (search a t (i+1)).1-(i+1)+1 := by omega
      rw [hl,vacancyFee_step]

theorem Image.first_eq (h : Image k a b) (hs : stop k m c < 2^A) :
    let p := min (a.gap+1) m*cursorWidth c
    absFind A m c b (m+1) (narrow A k) (narrow (cursorWidth m) 0) =
      (narrow (cursorWidth m) a.gap,p,vacancyFee A m a.gap p) := by
  have he := h.absFind_eq hs m 0 (zero_add m)
  simpa only [(gap_spec a).2.2.2,Nat.zero_mul,Nat.add_zero,Nat.sub_zero] using he

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat

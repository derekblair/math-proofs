import MathProofs.DyadicRank.StoredOrderSort
import MathProofs.DyadicRank.StoredEmitKeys
import MathProofs.DyadicRank.StoredPassResult

/-! Use the emitted count to locate the spare buffer. At exit the
sorted keys are in their original output interval. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

def collect (t : Shore) (a src dst w : ℕ) (b : Bank) : Emit.Sent :=
  let u := Emit.run t a src dst w b
  let v := divide w (dst+w*u.count) (Batch.bits u.count) dst u.count u.bank
  ⟨u.count,v.1,u.probes+v.2⟩

def endSort (dst w m : ℕ) := dst+w*m+w*m

def fee (w a v m : ℕ) := w*(a+v+m) + Batch.bits m*m*(6*w)

variable {N : Rows} {t : Shore} {xs : List ℕ} {src dst w : ℕ} {b : Bank}

theorem collect_spec (hw : t.2*xs.length ≤ 2^w) (hp : Packed src w b (Emit.serial N xs))
    (hd : src+w*(Emit.serial N xs).length ≤ dst)
    (hr : endSort dst w (keys N t xs).length ≤ b.size) :
    let ks := keys N t xs
    let z := collect t xs.length src dst w b
    z.count = ks.length ∧ Packed dst w z.bank (orderedKeys ks) ∧
      Window dst (endSort dst w ks.length) b z.bank ∧
      z.probes ≤ fee w xs.length (volume N xs) ks.length := by
  let ks := keys N t xs
  have hs : dst+w*ks.length ≤ endSort dst w ks.length := Nat.le_add_right ..
  obtain ⟨he,hu,hw',hc⟩ := Emit.run_spec hw hp hd (hs.trans hr)
  obtain ⟨ha,hv,hf⟩ := divide_spec hu le_rfl (hr.trans_eq hw'.size.symm)
    (k := Batch.bits ks.length) (clog_cover ks.length)
  simp only [collect,he]
  exact ⟨rfl,hv,(hw'.widen le_rfl hs).trans ha.window,Nat.add_le_add hc.le hf⟩

theorem to_file {ks : List ℕ} {p : ℕ} {l : Frame}
    (hp : Packed (l.base+l.w*p) l.w b ks) : File (peek l b) p ks := by
  induction ks generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨he,ht⟩ := Emit.packed_cons.mp hp
    refine ⟨he,ih ?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ht

theorem loaded (hk : Packed dst w b (orderedKeys (keys N t xs)))
    (hx : Packed (dst+w*(keys N t xs).length) w b xs)
    (hr : limit (layout N t xs dst w) ≤ b.size) :
    Input N t xs dst w b := by
  refine ⟨hr,to_file ?_,?_⟩
  · simpa only [layout,Nat.mul_zero,Nat.add_zero] using hk
  · intro i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    simp only [peek,start,layout,word,Nat.mul_add,← Nat.add_assoc]
    exact hx i hi

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort

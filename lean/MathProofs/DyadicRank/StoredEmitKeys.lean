import MathProofs.DyadicRank.StoredEmitKeysRow

/-! One length word precedes each compacted row in pool order. The
program reads the lengths from the input and obtains the destination
offsets from the counts returned by the row loops. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch fetch_probes)
open Lookup (Packed)

def serial (N : Rows) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (N x).length :: (N x ++ serial N xs)

theorem serial_length (N : Rows) (xs : List ℕ) :
    (serial N xs).length = xs.length + volume N xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hl : volume N (x :: xs) = (N x).length + volume N xs := by simp [volume]
    rw [serial,List.length_cons,List.length_append,ih,List.length_cons,hl]
    omega

def extra (d : ℕ) (z : Sent) : Sent := {z with probes := d+z.probes}

def poolLoop (t : Shore) (a w : ℕ) : ℕ → ℕ → ℕ → ℕ → Bank → Sent
  | 0, _, _, _, b => ⟨0,b,0⟩
  | m+1, i, src, dst, b =>
    let h := fetch w src b
    let u := rowLoop t a i w h.1.val (src+w) dst b
    let v := poolLoop t a w m (i+1) (src+w+w*h.1.val) (dst+w*u.count) u.bank
    extra h.2 (combine u v)

def run (t : Shore) (a src dst w : ℕ) (b : Bank) :=
  poolLoop t a w a 0 src dst b

variable {t : Shore} {N : Rows} {xs : List ℕ} {a i src dst w : ℕ} {b : Bank}

theorem Produced.header {m : ℕ} {ks : List ℕ} {z : Sent}
    (h : Produced dst w b m ks z) : Produced dst w b (m+1) ks (extra w z) := by
  refine ⟨h.count,h.packed,h.window,?_⟩
  simp only [extra,h.probes,Nat.mul_add,Nat.mul_one]
  omega

theorem pool_spec (hw : t.2*a ≤ 2^w) (hi : i+xs.length ≤ a)
    (hp : Packed src w b (serial N xs))
    (hd : src+w*(serial N xs).length ≤ dst)
    (hr : dst+w*(inspect N t a xs i).keys.length ≤ b.size) :
    Produced dst w b (serial N xs).length (inspect N t a xs i).keys
      (poolLoop t a w xs.length i src dst b) := by
  induction xs generalizing src dst b i with
  | nil => exact empty ..
  | cons x xs ih =>
    rw [serial] at hp
    obtain ⟨he,hp'⟩ := packed_cons.mp hp
    obtain ⟨hx,ht⟩ := packed_append.mp hp'
    rw [List.length_cons] at hi
    rw [serial,List.length_cons,List.length_append,Nat.mul_succ,Nat.mul_add] at hd
    have heq : (inspect N t a (x :: xs) i).keys =
        payload t a i (N x) ++ (inspect N t a xs (i+1)).keys := rfl
    rw [heq,List.length_append,Nat.mul_add] at hr
    have hu := row_spec hw (i := i) (by omega) hx (dst := dst) (by omega) (by omega)
    have hnext := ht.keep hu.window (Or.inl (by omega))
    simp only [heq,serial,List.length_cons,List.length_append,poolLoop,he,fetch_probes]
    refine (hu.join (ih (by omega) hnext (by omega) ?_)).header
    rw [hu.window.size,hu.count]
    omega

theorem run_spec (hw : t.2*xs.length ≤ 2^w) (hp : Packed src w b (serial N xs))
    (hd : src+w*(serial N xs).length ≤ dst)
    (hr : dst+w*(inspect N t xs.length xs 0).keys.length ≤ b.size) :
    let ks := (inspect N t xs.length xs 0).keys
    let z := run t xs.length src dst w b
    z.count = ks.length ∧ Packed dst w z.bank ks ∧ Window dst (dst+w*ks.length) b z.bank ∧
      z.probes = w*(xs.length+volume N xs+ks.length) := by
  have h := pool_spec hw (i := 0) (by omega) hp hd hr
  rw [serial_length] at h
  exact ⟨h.count,h.packed,h.window,h.probes⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit

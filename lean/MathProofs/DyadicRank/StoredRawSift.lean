import MathProofs.DyadicRank.StoredRawSupport

/-! In-place compaction. The destination may equal the current
read address. At most one write follows each read, so the unread
suffix remains available even when no duplicate has occurred. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch put store_spec fetch_probes put_probes)
open Arena (Word)
open Lookup (Packed)
open Emit (Sent Produced packed_cons)

def push (p dst w : ℕ) (z : Word w × ℕ) (b : Bank) : Sent :=
  if p ≤ z.1.val then
    let r := put w dst z.1 b
    ⟨1,r.1,z.2+r.2⟩
  else ⟨0,b,z.2⟩

def scan (w : ℕ) : ℕ → ℕ → ℕ → ℕ → Bank → Sent
  | 0, _, _, _, b => ⟨0,b,0⟩
  | m+1, p, src, dst, b =>
    let z := fetch w src b
    let u := push p dst w z b
    Emit.combine u (scan w m (max p (z.1.val+1)) (src+w) (dst+w*u.count) u.bank)

variable {j src dst w : ℕ} {b : Bank}

theorem push_spec (p : ℕ) (he : (fetch w src b).1.val = j) (hr : dst+w ≤ b.size) :
    Produced dst w b 1 (piece p j) (push p dst w (fetch w src b) b) := by
  by_cases h : p ≤ j
  · obtain ⟨hu,hv⟩ := store_spec (fetch w src b).1 hr
    simp only [push,he,fetch_probes,ite_eq_left h,piece]
    refine ⟨rfl,packed_cons.mpr ⟨(congrArg Fin.val hv).trans he,?_⟩,?_,?_⟩
    · simp [Packed]
    · rw [List.length_singleton,Nat.mul_one]
      exact hu
    · simp only [put_probes,List.length_singleton,Nat.mul_add,Nat.mul_one]
  · simp only [push,he,fetch_probes,ite_eq_right h,piece]
    exact ⟨rfl,by simp [Packed],Window.refl ..,by simp⟩

theorem scan_spec {js : List ℕ} (hp : Packed src w b js) (hd : dst ≤ src)
    (hr : src+w*js.length ≤ b.size) (p : ℕ) :
    Produced dst w b js.length (sift p js) (scan w js.length p src dst b) := by
  induction js generalizing p src dst b with
  | nil => exact Emit.empty ..
  | cons j js ih =>
    obtain ⟨he,hp'⟩ := packed_cons.mp hp
    rw [List.length_cons,Nat.mul_succ] at hr
    have hu := push_spec p he (dst := dst) (by omega)
    have hl := Nat.mul_le_mul_left w (piece_le p j)
    rw [Nat.mul_one] at hl
    have ht := hp'.keep hu.window (.inr (by omega))
    rw [List.length_cons,scan,sift,Nat.add_comm js.length 1]
    dsimp only
    rw [he]
    refine hu.join (ih ht ?_ ?_ _)
    · rw [hu.count]
      omega
    · rw [hu.window.size]
      omega

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw

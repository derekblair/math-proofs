import MathProofs.DyadicRank.StoredLookupSearch

/-! Split packed input at a length word or after a payload. Consecutive
emissions occupy adjacent intervals, even when one interval is empty. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch)
open Lookup (Packed)

variable {src dst w j m n : ℕ} {b : Bank} {xs ys : List ℕ}

theorem packed_cons : Packed src w b (j :: xs) ↔
    (fetch w src b).1.val = j ∧ Packed (src+w) w b xs := by
  constructor
  · intro hp
    refine ⟨by simpa only [Nat.mul_zero,Nat.add_zero,List.getElem_cons_zero] using hp 0 (by simp),fun i hi => ?_⟩
    have h := hp (i+1) (by simpa using hi)
    rw [Nat.mul_succ,show src+(w*i+w) = src+w+w*i by omega,List.getElem_cons_succ] at h
    exact h
  · rintro ⟨he,hp⟩ i hi
    cases i with
    | zero => simpa using he
    | succ i =>
      rw [Nat.mul_succ,show src+(w*i+w) = src+w+w*i by omega,List.getElem_cons_succ]
      exact hp i (Nat.lt_of_succ_lt_succ hi)

theorem packed_append : Packed src w b (xs ++ ys) ↔
    Packed src w b xs ∧ Packed (src+w*xs.length) w b ys := by
  induction xs generalizing src with
  | nil => simp [Packed]
  | cons x xs ih =>
    rw [List.cons_append,packed_cons,ih,packed_cons,List.length_cons,Nat.mul_succ,
      show src+(w*xs.length+w) = src+w+w*xs.length by omega,and_assoc]

structure Sent where
  count : ℕ
  bank : Bank
  probes : ℕ

def combine (u v : Sent) : Sent := ⟨u.count+v.count,v.bank,u.probes+v.probes⟩

structure Produced (dst w : ℕ) (b : Bank) (reads : ℕ) (ks : List ℕ) (z : Sent) : Prop where
  count : z.count = ks.length
  packed : Packed dst w z.bank ks
  window : Window dst (dst+w*ks.length) b z.bank
  probes : z.probes = w*(reads+ks.length)

theorem empty (dst w : ℕ) (b : Bank) : Produced dst w b 0 [] ⟨0,b,0⟩ :=
  ⟨rfl,by simp [Packed],Window.refl ..,rfl⟩

theorem Produced.join {u v : Sent} (hu : Produced dst w b m xs u)
    (hv : Produced (dst+w*u.count) w u.bank n ys v) :
    Produced dst w b (m+n) (xs ++ ys) (combine u v) := by
  rw [hu.count] at hv
  constructor
  · simp only [combine,hu.count,hv.count,List.length_append]
  · exact packed_append.mpr ⟨hu.packed.keep hv.window (Or.inl le_rfl),hv.packed⟩
  · rw [List.length_append,Nat.mul_add]
    refine (hu.window.widen le_rfl ?_).trans (hv.window.widen ?_ ?_) <;> omega
  · simp only [combine,hu.probes,hv.probes,List.length_append,Nat.mul_add]
    omega

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit

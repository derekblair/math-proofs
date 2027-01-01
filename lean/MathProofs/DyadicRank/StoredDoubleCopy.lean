import MathProofs.DyadicRank.StoredLabelNames

/-! Expansion only needs a one-sided merge. Charge one read and
one write per payload word, including repeated targets. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch put store_spec fetch_probes put_probes)
open Arena (narrow narrow_ok)
open Lookup (Packed)
open Emit (Sent Produced)

def word (w dst x : ℕ) (b : Bank) : Sent :=
  let u := put w dst (narrow w x) b
  ⟨1,u.1,u.2⟩

variable {src dst w x : ℕ} {b : Bank} {xs : List ℕ}

theorem word_spec (hx : x < 2^w) (hr : dst+w ≤ b.size) :
    Produced dst w b 0 [x] (word w dst x b) := by
  obtain ⟨hu,hv⟩ := store_spec (narrow w x) hr
  refine ⟨rfl,Emit.packed_cons.mpr ⟨(congrArg Fin.val hv).trans (narrow_ok _ _ hx),?_⟩,?_,?_⟩
  · simp [Packed]
  · rw [List.length_singleton,Nat.mul_one]
    exact hu
  · simp [word,put_probes]

theorem prepend {k : ℕ} {z : Sent} (hu : Produced dst w b 0 [x] (word w dst x b))
    (hv : Produced (dst+w) w (word w dst x b).bank k xs z) :
    Produced dst w b k ([x] ++ xs) (Emit.combine (word w dst x b) z) := by
  have he : dst+w*(word w dst x b).count = dst+w := by rw [hu.count,List.length_singleton,Nat.mul_one]
  rw [← he] at hv
  simpa only [Nat.zero_add] using hu.join hv

theorem copy_probes (w k src mid dst : ℕ) (b : Bank) :
    (Sort.drain w k src mid dst k 0 b).2 = w*(k+k) := by
  induction k generalizing src mid dst b with
  | zero => simp [Sort.drain]
  | succ k ih =>
    simp only [Sort.drain,Sort.choose,fetch_probes,put_probes,ih]
    ring

def copy (w k src dst : ℕ) (b : Bank) : Sent :=
  let u := Sort.combine w src src dst k 0 b
  ⟨k,u.1,u.2⟩

theorem copy_spec (hp : Packed src w b xs) (hd : src+w*xs.length ≤ dst)
    (hr : dst+w*xs.length ≤ b.size) :
    Produced dst w b xs.length xs (copy w xs.length src dst b) := by
  obtain ⟨hu,hv,_⟩ := Sort.copy_spec hp hr (.inl hd)
  exact ⟨rfl,hv,hu,copy_probes ..⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double

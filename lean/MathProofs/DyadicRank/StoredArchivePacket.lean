import MathProofs.DyadicRank.StoredArchiveRead

/-! A packet holds the rank and support length followed by just
the support keys and the row-major coefficients. Neither the sort
buffer nor the selector square is copied out. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Emit (Produced Sent)
open Lookup (Packed)

def packet (x : ℕ) (l : Frame) (b : Bank) :=
  [l.a] ++ ([l.m] ++ (words l.base l.w l.m b ++ words (limit l) l.w (l.a*x) b))

def save (x : ℕ) (l : Frame) (s : ℕ) (b : Bank) : Sent :=
  let u := Double.word l.w s l.a b
  let v := Double.word l.w (s+l.w) l.m u.bank
  let y := Double.copy l.w l.m l.base (s+l.w+l.w) v.bank
  let z := Double.copy l.w (l.a*x) (limit l) (s+l.w+l.w+l.w*l.m) y.bank
  Emit.combine u (Emit.combine v (Emit.combine y z))

variable {x s : ℕ} {l : Frame} {b : Bank}

theorem packet_length (x : ℕ) (l : Frame) (b : Bank) :
    (packet x l b).length = 2+l.m+l.a*x := by
  simp only [packet,List.length_append,List.length_singleton,length]
  omega

theorem line_eq (l : Frame) (x : ℕ) : Project.line l x = limit l + l.w*(l.a*x) := by
  rw [Project.line,Project.pos,Nat.mul_assoc]

theorem keys_end (l : Frame) (x : ℕ) : l.base+l.w*l.m ≤ Project.line l x := by
  rw [line_eq,limit]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left l.w
    (show l.m ≤ total l.a l.m by unfold total; omega)) _).trans (Nat.le_add_right ..)

set_option maxHeartbeats 1000000 in
theorem save_spec (ha : l.a < 2^l.w) (hm : l.m < 2^l.w) (hd : Project.line l x ≤ s)
    (hr : s+l.w*(2+l.m+l.a*x) ≤ b.size) :
    Produced s l.w b (l.m+l.a*x) (packet x l b) (save x l s b) := by
  have he := (keys_end l x).trans hd
  rw [line_eq] at hd
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_two] at hr
  have hu := Double.word_spec (dst := s) (b := b) ha (by omega)
  have hv := Double.word_spec (dst := s+l.w) (b := (Double.word l.w s l.a b).bank) hm
    (by rw [hu.window.size]; omega)
  have h₁ := packed l.base l.w l.m b
  have h₂ := packed (limit l) l.w (l.a*x) b
  have h₁' := (h₁.keep hu.window (.inl (by rw [length]; omega))).keep hv.window
    (.inl (by rw [length]; omega))
  have h₂' := (h₂.keep hu.window (.inl (by rw [length]; omega))).keep hv.window
    (.inl (by rw [length]; omega))
  have hy := Double.copy_spec h₁' (dst := s+l.w+l.w)
    (by rw [length]; omega) (by rw [length,hv.window.size,hu.window.size]; omega)
  rw [length] at hy
  have hz := Double.copy_spec (h₂'.keep hy.window (.inl (by rw [length]; omega)))
    (dst := s+l.w+l.w+l.w*l.m) (by rw [length]; omega)
    (by rw [length,hy.window.size,hv.window.size,hu.window.size]; omega)
  rw [length] at hz
  exact Double.prepend hu (Double.prepend hv (hy.join hz))

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive

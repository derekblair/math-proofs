import MathProofs.DyadicRank.StoredArchiveWidth

/-! A physical pass over the archive. Reading the paired headers
suffices to skip all payloads, even when the rank vanishes. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch)
open Lookup (Packed)

def scan (w : ℕ) (b : Bank) : List Job → ℕ → ℕ × ℕ
  | [], s => (s,0)
  | j :: js, s =>
    let u := header s w j.size b
    let v := scan w b js u.next
    (v.1,u.probes+v.2)

variable {q n w s : ℕ} [Fact q.Prime] {N : Rows} {js : List Job}
  {b : Bank} {xs : List ℕ}

theorem scan_spec (ht : Tape q n w N js xs) (hp : Packed s w b xs) :
    scan w b js s = (s+w*xs.length,2*w*js.length) := by
  induction ht generalizing s with
  | nil => simp [scan]
  | @cons j js xs ys hv _ ih =>
    obtain ⟨hu,hw⟩ := Emit.packed_append.mp hp
    obtain ⟨_,he,hc,_⟩ := hv s b hu
    rw [scan,he,hc,ih hw,List.length_append,List.length_cons,Nat.mul_succ,Nat.mul_add]
    simp only [Nat.add_assoc,Nat.add_comm (2*w) (2*w*js.length)]

theorem Stored.scan_end {p : Plan} {r : ℕ} {z : Emit.Sent} (hz : Stored p q r N z) :
    scan p.w z.bank p.jobs p.top = (p.top+p.w*z.count,4*p.w*(p.n-1)) := by
  obtain ⟨xs,ht,hc,hp⟩ := hz.tape
  rw [scan_spec ht hp,p.count,hc]
  congr 1
  ring

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive

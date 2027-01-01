import MathProofs.DyadicRank.CompactScan

/-! Refine the prefix computation with two bounded cursors. Count
bit probes and adder columns separately, including at zero capacity. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Cache.Slots.Deferred (cursorWidth advance advance_spec)
open Arena (Word narrow narrow_ok)
open Slab (fetch fetch_probes)
variable {m c k : ℕ} {a : Pool m c}

def port (m c : ℕ) := cursorWidth (m*cursorWidth c)

def Pool.walk (a : Pool m c) :
    ℕ → (Word (port m c) × Word (cursorWidth c)) × ℕ × ℕ
  | 0 => ((narrow _ 0,narrow _ 0),0,0)
  | j+1 =>
    let t := a.walk j
    let d := cursorWidth c
    let x := fetch d t.1.1.val a.table
    let u := advance (port m c) t.1.1.val d
    let v := advance d t.1.2.val x.1.val
    ((u.1,v.1),t.2.1+x.2,t.2.2+(u.2+v.2))

theorem walk_eq (h : a.Fits) (hk : k ≤ m) :
    a.walk k = ((narrow (port m c) (k*cursorWidth c),narrow (cursorWidth c) (a.pos k)),
      k*cursorWidth c,k*(port m c+cursorWidth c)) := by
  induction k with
  | zero => simp only [Pool.walk,Pool.pos,Nat.zero_mul]
  | succ k ih =>
    let d := cursorWidth c
    have hu : k*d+d < 2^port m c := (h.addresses hk).2.1
    have hv : a.pos k+a.len k < 2^d := (h.addresses hk).2.2.2
    have hi := narrow_ok (port m c) (k*d) (by omega)
    have hj := narrow_ok d (a.pos k) (by omega)
    have he : (fetch d (k*d) a.table).1.val = a.len k := rfl
    have hx := (advance_spec hu).1
    have hy := (advance_spec hv).1
    dsimp only [d] at hi hj he hx hy
    simp only [Pool.walk,ih (by omega),hi,hj,he,hx,hy,fetch_probes,Nat.succ_mul,Pool.pos]

theorem walk_tally (h : a.Fits) (hk : k ≤ m) :
    ((a.walk k).1.2.val,(a.walk k).2.1) = a.tally k := by
  have hp := ((pos_mono a hk).trans h.bound).trans_lt (Packed.vertex_fit c)
  rw [walk_eq h hk,tally_eq]
  exact Prod.ext (narrow_ok _ _ hp) rfl

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction

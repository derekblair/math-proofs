import MathProofs.DyadicRank.FlatReserveAdd

/-! Read the handle count high bit first. Each bit costs two adders.
Only the cursor and its overflow flag pass from one round to the next.
Input lengths, high-bit guards, wiring and control are separate. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Arena (Word narrow)
open Cache.Slots.Deferred (cursorWidth)

def timesAddr {A : ℕ} (d : Option (Word A)) : ℕ → ℕ → Option (Word A) × ℕ
  | 0, _ => (addr A 0,0)
  | b+1, m =>
    let h := timesAddr d b (m/2)
    let u := addAddr h.1 h.1
    let v := addAddr u.1 (if m%2 = 0 then addr A 0 else d)
    (v.1,h.2+(u.2+v.2))

theorem timesAddr_eq (A d b m : ℕ) (hm : m < 2^b) :
    timesAddr (addr A d) b m = (addr A (m*d),b*(A+A)) := by
  induction b generalizing m with
  | zero =>
    rw [pow_zero] at hm
    simp only [timesAddr,show m = 0 by omega,Nat.zero_mul]
  | succ b ih =>
    have hh : m/2 < 2^b := by rw [pow_succ] at hm; omega
    by_cases he : m%2 = 0
    · have hs : m/2*d+m/2*d+0 = m*d := by
        rw [Nat.add_zero,← Nat.add_mul,show m/2+m/2 = m by omega]
      simp only [timesAddr,ih _ hh,ite_eq_left he,addAddr_eq,hs,Nat.succ_mul]
    · have hs : m/2*d+m/2*d+d = m*d := by
        rw [← Nat.add_mul,← Nat.succ_mul,show (m/2+m/2).succ = m by omega]
      simp only [timesAddr,ih _ hh,ite_eq_right he,addAddr_eq,hs,Nat.succ_mul]

def reserveFee (A _k m _c : ℕ) := cursorWidth m*(A+A)+A+A

def reserve (A k m c : ℕ) : Option (Word A) × ℕ :=
  let w := timesAddr (addr A (cursorWidth c)) (cursorWidth m) m
  let b := addAddr (addr A k) w.1
  let e := addAddr b.1 (addr A c)
  (e.1,w.2+b.2+e.2)

theorem reserve_eq (A k m c : ℕ) :
    reserve A k m c = (if k+m*cursorWidth c+c < 2^A then
      some (narrow A (k+m*cursorWidth c+c)) else none,reserveFee A k m c) := by
  change reserve A k m c = (addr A (k+m*cursorWidth c+c),reserveFee A k m c)
  have ht := timesAddr_eq A (cursorWidth c) (cursorWidth m) m (Packed.vertex_fit m)
  simp only [reserve,ht,addAddr_eq,reserveFee]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat

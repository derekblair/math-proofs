import MathProofs.DyadicRank.FlatReserveWalk

/-! A nonempty slot advances both the handle and the absolute
directory address. Even a full table pays for the final comparison. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth advance before)
open Arena (Word narrow)
open Slab (Bank fetch)

def absFind (A m c : ℕ) (b : Bank) :
    ℕ → Word A → Word (cursorWidth m) → Word (cursorWidth m) × ℕ × ℕ
  | 0, _, i => (i,0,0)
  | fuel+1, j, i =>
    let s := before i (narrow _ m)
    if s.1 then
      let d := cursorWidth c
      let x := fetch d j.val b
      let z := before (narrow d 0) x.1
      if z.1 then
        let u := advance A j.val d
        let v := advance (cursorWidth m) i.val 1
        let y := absFind A m c b fuel u.1 v.1
        (y.1,y.2.1+x.2,y.2.2+s.2+z.2+(u.2+v.2))
      else (i,x.2,s.2+z.2)
    else (i,0,s.2)

def vacancyFee (A m skipped probes : ℕ) :=
  (skipped+1)*cursorWidth m+probes+skipped*(A+cursorWidth m)

theorem vacancyFee_step (A m j r d : ℕ) :
    vacancyFee A m (j+1) (r+d) =
      vacancyFee A m j r+cursorWidth m+d+(A+cursorWidth m) := by
  unfold vacancyFee
  ring

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat

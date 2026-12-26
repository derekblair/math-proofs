import MathProofs.DyadicRank.CountWriter
import MathProofs.DyadicRank.StackSurvey

/-! Measure the total tape length and the longest directed rectangle
together. The extra charge records only the maximum tests. The common
writer already charges the length reads and cursor additions. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred
open Arena Route Sparse

variable {n d L : ℕ} {vs : List (Fin n)}

/-- Reference maximum, with zero for an empty directory. -/
def longest : (d : ℕ) → (vs : List (Fin n)) → Archive d vs → ℕ
  | 0, _, _ => 0
  | d+1, vs, f =>
    max (max (longest d (left vs) f.1) (longest d (right vs) f.2.1))
      (max f.2.2.1.counts.size f.2.2.2.counts.size)

private theorem count_len (a : Array (CellWord n)) : a.toList.length = a.size := by simp

theorem longest_le (f : Archive d vs) : longest d vs f ≤ (flatten d vs f).length := by
  induction d generalizing vs with
  | zero => exact le_rfl
  | succ d ih =>
    have hl := ih f.1
    have hu := ih f.2.1
    simp only [longest,flatten,List.length_append,count_len]
    omega

structure Sizing where
  total : ℕ
  high : ℕ
  extra : ℕ

def Sizing.add (s : Sizing) (L m : ℕ) : Sizing :=
  let u := advance L s.total m
  let v := BufferStack.observe L s.high m
  ⟨u.1.val,v.1,s.extra+v.2⟩

theorem Sizing.add_spec (s : Sizing) (m : ℕ) (ht : s.total+m < 2^L) (hh : s.high < 2^L) :
    s.add L m = ⟨s.total+m,max s.high m,s.extra+2*(L+1)⟩ := by
  simp only [Sizing.add,(advance_spec ht).2,BufferStack.observe_spec hh (show m < 2^L by omega)]

def sizeCounts (L : ℕ) : (d : ℕ) → (vs : List (Fin n)) → Archive d vs → Sizing → Sizing
  | 0, _, _, s => s
  | d+1, vs, f, s =>
    let l := sizeCounts L d (left vs) f.1 s
    let u := sizeCounts L d (right vs) f.2.1 l
    let x := u.add L f.2.2.1.counts.size
    x.add L f.2.2.2.counts.size

theorem sizeCounts_spec (f : Archive d vs) (s : Sizing)
    (ht : s.total+(flatten d vs f).length < 2^L) (hh : s.high < 2^L) :
    sizeCounts L d vs f s =
      ⟨s.total+(flatten d vs f).length,max s.high (longest d vs f),
        s.extra+directoryFee d*(2*(L+1))⟩ := by
  induction d generalizing vs s with
  | zero => simp [sizeCounts,flatten,longest,directoryFee]
  | succ d ih =>
    have hl := longest_le f.1
    have hu := longest_le f.2.1
    simp only [flatten,List.length_append,count_len] at ht ⊢
    let l : Sizing := ⟨s.total+(flatten d (left vs) f.1).length,
      max s.high (longest d (left vs) f.1),s.extra+directoryFee d*(2*(L+1))⟩
    let u : Sizing := ⟨l.total+(flatten d (right vs) f.2.1).length,
      max l.high (longest d (right vs) f.2.1),l.extra+directoryFee d*(2*(L+1))⟩
    let x : Sizing := ⟨u.total+f.2.2.1.counts.size,max u.high f.2.2.1.counts.size,u.extra+2*(L+1)⟩
    have el : sizeCounts L d (left vs) f.1 s = l := ih f.1 s (by omega) hh
    have eu : sizeCounts L d (right vs) f.2.1 l = u :=
      ih f.2.1 l (by dsimp only [l]; omega) (by dsimp only [l]; omega)
    have ex : u.add L f.2.2.1.counts.size = x :=
      Sizing.add_spec u _ (by dsimp only [u,l]; omega) (by dsimp only [u,l]; omega)
    have ey := Sizing.add_spec (L := L) x f.2.2.2.counts.size
      (by dsimp only [x,u,l]; omega) (by dsimp only [x,u,l]; omega)
    simp only [sizeCounts,el,eu,ex,ey]
    simp only [x,u,l,longest,directoryFee,add_mul,add_assoc,max_assoc,two_mul]

end DyadicRank.Cache.Slots.Deferred

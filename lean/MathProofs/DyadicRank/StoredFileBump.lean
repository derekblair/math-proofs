import MathProofs.DyadicRank.StoredFileImage

/-! A reverse increment reads the just-written bank. This also
covers collisions of either input with the cleared destination. -/
noncomputable section
namespace DyadicRank.StoredFile
open Arena (Word)
open StoredBatch.Packed (port stop)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] {k A b : ℕ} {d : Bank} {r : Array (Word b)}

def inc (A k b q : ℕ) (d : Bank) (i : I) (v : ℕ) :=
  let x := read A k b d i
  let y := Bits.plus b q x.1 v
  let z := put A k b d i y.1
  (z.1,y.2+x.2+z.2)

theorem inc_spec (h : Image I k d r) (ha : stop k (Fintype.card I) b < 2^A)
    (q : ℕ) (i : I) (v : ℕ) :
    let x := inc A k b q d i v
    let y := Tape.Ram.inc q r i v
    Image I k x.1 y.1 ∧ Window k (stop k (Fintype.card I) b) d x.1 ∧
      x.2 = y.2 + 2*port A (Fintype.card I) b := by
  obtain ⟨hi,hw,hc⟩ := put_spec h ha i (Bits.plus b q (Tape.Ram.read r i) v).1
  simp only [inc,Tape.Ram.inc,read_eq h ha,hc,two_mul,Nat.add_assoc]
  exact ⟨hi,hw,by trivial⟩

def propagate (A k b q : ℕ) (d : Bank) (j i l : I) (s t : ℕ) :=
  let x := put A k b d j 0
  let y := inc A k b q x.1 i s
  let z := inc A k b q y.1 l t
  (z.1,x.2+y.2+z.2)

theorem propagate_spec (h : Image I k d r) (ha : stop k (Fintype.card I) b < 2^A)
    (q : ℕ) (j i l : I) (s t : ℕ) :
    let x := propagate A k b q d j i l s t
    let y := Tape.Ram.propagate q r j i l s t
    Image I k x.1 y.1 ∧ Window k (stop k (Fintype.card I) b) d x.1 ∧
      x.2 = y.2 + 5*port A (Fintype.card I) b := by
  obtain ⟨hx,wx,cx⟩ := put_spec h ha j 0
  obtain ⟨hy,wy,cy⟩ := inc_spec hx ha q i s
  obtain ⟨hz,wz,cz⟩ := inc_spec hy ha q l t
  refine ⟨hz,(wx.trans wy).trans wz,?_⟩
  dsimp only [propagate,Tape.Ram.propagate]
  rw [cx,cy,cz]
  ring

end DyadicRank.StoredFile

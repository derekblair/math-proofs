import MathProofs.DyadicRank.StoredFileBump

/-! Save the old adjoint once before clearing the destination.
A clear needs one register port, an addition or product six. -/
noncomputable section
namespace DyadicRank.StoredFile
open Arena (Word)
open Tape (Frame)
open StoredBatch.Packed (port stop)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] {k A b : ℕ} {d : Bank} {r : Array (Word b)}

def pop (A k b q : ℕ) (d : Bank) : Frame I ℕ → Bank × ℕ
  | .clear j => put A k b d j 0
  | .add j i l =>
    let g := read A k b d j
    let z := propagate A k b q d j i l g.1 g.1
    (z.1,g.2+z.2)
  | .mul j i l x y =>
    let g := read A k b d j
    let s := Bits.times b q y b g.1
    let t := Bits.times b q x b g.1
    let z := propagate A k b q d j i l s.1 t.1
    (z.1,g.2+s.2+t.2+z.2)

theorem pop_spec (h : Image I k d r) (ha : stop k (Fintype.card I) b < 2^A)
    (q : ℕ) (f : Frame I ℕ) :
    let x := pop A k b q d f
    let y := Tape.Ram.pop q r f
    Image I k x.1 y.1 ∧ Window k (stop k (Fintype.card I) b) d x.1 ∧
      x.2 ≤ y.2 + 6*port A (Fintype.card I) b := by
  cases f with
  | clear j =>
    obtain ⟨hi,hw,hc⟩ := put_spec h ha j 0
    refine ⟨hi,hw,?_⟩
    simp only [pop,Tape.Ram.pop,hc]
    omega
  | add j i l =>
    obtain ⟨hi,hw,hc⟩ := propagate_spec h ha q j i l (Tape.Ram.read r j) (Tape.Ram.read r j)
    simp only [pop,Tape.Ram.pop,read_eq h ha,hc]
    exact ⟨hi,hw,by omega⟩
  | mul j i l x y =>
    obtain ⟨hi,hw,hc⟩ := propagate_spec h ha q j i l (Bits.times b q y b (Tape.Ram.read r j)).1
      (Bits.times b q x b (Tape.Ram.read r j)).1
    simp only [pop,Tape.Ram.pop,read_eq h ha,hc]
    exact ⟨hi,hw,by omega⟩

end DyadicRank.StoredFile

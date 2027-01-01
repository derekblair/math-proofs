import MathProofs.DyadicRank.StoredTranslateRise

/-! The two accumulations run in order on the updated register bank.
A constant needs only the clearing write. -/
noncomputable section
namespace DyadicRank.StoredTranslate.Machine
open Tape (Frame)
open StoredReserve (Program Files localRun)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {ws : List ℕ} {m b : ℕ} {I : Type} [Fintype I] (x : Machine ws I m b)

def inc (q : ℕ) (i : I) (u : ℕ) : Program ws Unit :=
  chain (x.read i) fun t => x.put i (Bits.plus b q t u).1

def propagate (q : ℕ) (j i l : I) (u v : ℕ) : Program ws Unit :=
  chain (x.put j 0) fun _ => chain (x.inc q i u) fun _ => x.inc q l v

def pop (q : ℕ) : Frame I ℕ → Program ws Unit
  | .clear j => x.put j 0
  | .add j i l => chain (x.read j) fun g => x.propagate q j i l g g
  | .mul j i l u v => chain (x.read j) fun g =>
      x.propagate q j i l (Bits.times b q v b g).1 (Bits.times b q u b g).1

theorem inc_run (A q : ℕ) (f : Files ws) (d a : Bank) (i : I) (v : ℕ) :
    localRun A (x.inc q i v) (x.mount f d a) =
      ((),x.mount f (StoredFile.inc x.D 0 b q d i v).1 a,2*x.regs.rate A) := by
  simp only [inc,chain_run,read_run,put_run,StoredFile.inc,two_mul]

theorem propagate_run (A q : ℕ) (f : Files ws) (d a : Bank) (j i l : I) (u v : ℕ) :
    localRun A (x.propagate q j i l u v) (x.mount f d a) =
      ((),x.mount f (StoredFile.propagate x.D 0 b q d j i l u v).1 a,5*x.regs.rate A) := by
  simp only [propagate,chain_run,put_run,inc_run,StoredFile.propagate]
  rw [show x.regs.rate A + (2*x.regs.rate A + 2*x.regs.rate A) = 5*x.regs.rate A by ring]

theorem pop_run (A q : ℕ) (f : Files ws) (d a : Bank) (v : Frame I ℕ) :
    Runs A (x.mount f d a) (x.pop q v) () (x.mount f (StoredFile.pop x.D 0 b q d v).1 a)
      (6*x.regs.rate A) := by
  cases v with
  | clear j => exact ⟨_,by show x.regs.rate A ≤ 6*x.regs.rate A; omega,x.put_run A f d a j 0⟩
  | add j i l =>
    refine ⟨_,le_rfl,?_⟩
    simp only [pop,chain_run,read_run,propagate_run,StoredFile.pop]
    rw [show x.regs.rate A + 5*x.regs.rate A = 6*x.regs.rate A by ring]
  | mul j i l u v =>
    refine ⟨_,le_rfl,?_⟩
    simp only [pop,chain_run,read_run,propagate_run,StoredFile.pop]
    rw [show x.regs.rate A + 5*x.regs.rate A = 6*x.regs.rate A by ring]

end DyadicRank.StoredTranslate.Machine

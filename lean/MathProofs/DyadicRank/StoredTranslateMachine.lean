import MathProofs.DyadicRank.StoredTranslatePoint

/-! A machine holds the two span numbers used by playback. Mount
describes the local contents for the simulation only. Writes are
issued as individual commands, even when the operands coincide. -/
noncomputable section
namespace DyadicRank.StoredTranslate
open Arena (Word narrow)
open Batch (bits)
open StoredReserve (Program Files localRun)
open Tape.Ram (addrBits)
open StoredBatch.Packed (stride)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {ws : List ℕ} {R S : Type} {A c c' m b : ℕ} {I : Type} [Fintype I]

def Runs (A : ℕ) (f : Files ws) (p : Program ws R) (x : R) (g : Files ws) (c : ℕ) :=
  ∃ u ≤ c, localRun A p f = (x,g,u)

theorem Runs.done (A : ℕ) (f : Files ws) (x : R) (c : ℕ) :
    Runs A f (.done x) x f c := ⟨0,Nat.zero_le _,rfl⟩

theorem Runs.thenDo {f g l : Files ws} {p : Program ws R} {x : R} {y : S}
    (h : Runs A f p x g c) {k : R → Program ws S} (t : Runs A g (k x) y l c') :
    Runs A f (chain p k) y l (c+c') := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,ht⟩ := t
  exact ⟨u+v,Nat.add_le_add hu hv,by simp only [chain_run,he,ht]⟩

theorem Runs.more {f g : Files ws} {p : Program ws R} {x : R}
    (h : Runs A f p x g c) (hc : c ≤ c') : Runs A f p x g c' := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨u,hu.trans hc,he⟩

structure Machine (ws : List ℕ) (I : Type) [Fintype I] (m b : ℕ) where
  regs : Block ws (Fintype.card I) b
  tape : Block ws m (stride b (addrBits I))
  apart : regs.slot ≠ tape.slot

namespace Machine
variable (x : Machine ws I m b)

def D := bits (ws[x.regs.slot.val])
def G := bits (ws[x.tape.slot.val])

def mount (f : Files ws) (d a : Bank) : Files ws :=
  Function.update (Function.update f x.tape.slot a) x.regs.slot d

theorem reg_at (f : Files ws) (d a : Bank) : x.mount f d a x.regs.slot = d := by
  simp only [mount,Function.update_self]

theorem tape_at (f : Files ws) (d a : Bank) : x.mount f d a x.tape.slot = a := by
  simp only [mount,Function.update_of_ne (Ne.symm x.apart),Function.update_self]

theorem update_tape (f : Files ws) (d a v : Bank) :
    Function.update (x.mount f d a) x.tape.slot v = x.mount f d v := by
  funext i
  by_cases h : i = x.tape.slot
  · subst i; rw [Function.update_self,tape_at]
  rw [Function.update_of_ne h]
  by_cases hr : i = x.regs.slot
  · subst i; rw [reg_at,reg_at]
  simp only [mount,Function.update_of_ne hr,Function.update_of_ne h]

def read (i : I) : Program ws ℕ :=
  chain (x.regs.get (Fintype.equivFin I i)) fun v => .done v.val

def put (i : I) (v : ℕ) : Program ws Unit :=
  x.regs.put (Fintype.equivFin I i) (narrow b v)

theorem read_run (A : ℕ) (f : Files ws) (d a : Bank) (i : I) :
    localRun A (x.read i) (x.mount f d a) =
      ((StoredFile.read x.D 0 b d i).1,x.mount f d a,x.regs.rate A) := by
  have h : 0+Fintype.card I*b < 2^x.D := x.regs.room.trans_lt (Batch.lt_two_pow _)
  simp only [read,chain_run,Block.get_run,localRun,reg_at,Nat.add_zero,StoredFile.read,
    MomentPacked.Cursor.get_eq _ _ h]

theorem put_run (A : ℕ) (f : Files ws) (d a : Bank) (i : I) (v : ℕ) :
    localRun A (x.put i v) (x.mount f d a) =
      ((),x.mount f (StoredFile.put x.D 0 b d i v).1 a,x.regs.rate A) := by
  have h : 0+Fintype.card I*b < 2^x.D := x.regs.room.trans_lt (Batch.lt_two_pow _)
  simp only [put,Block.put_run,reg_at,StoredFile.put,MomentPacked.Cursor.set_eq _ _ _ h]
  simp only [mount,Function.update_idem]

end Machine
end DyadicRank.StoredTranslate

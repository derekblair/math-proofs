import MathProofs.DyadicRank.StoredTranslatePorts
import MathProofs.DyadicRank.StoredArenaBanks

/-! Generate a command for each gated source word, then one for the
stop. Use the capacity cursor until closing the stream. No request
depends on contents of the dirty bank. -/
noncomputable section
namespace DyadicRank.StoredTranslate
open Arena (Word narrow)
open Batch (bits lt_two_pow)
open Tape (Code)
open StoredNumber (Reg width)
open StoredSource (endWord capacity)
open StoredSink (emit finish pack step)
open StoredReserve (Files Program localRun)
open Cache.Slots.Deferred (advance)
variable {ws : List ℕ} {n p k L t : ℕ}

def write (s : Block ws t (StoredSource.width (width n p k))) :
    Code (Reg n p k) → Word (bits t) → Program ws Unit
  | [], i =>
    if h : i.val < t then s.put ⟨i.val,h⟩ (endWord (width n p k)) else .done ()
  | (j,g)::ps, i =>
    if h : i.val < t then
      chain (s.put ⟨i.val,h⟩ (pack j g).1) fun _ =>
        write s ps (advance (bits t) i.val 1).1
    else .done ()

set_option maxHeartbeats 1200000 in
theorem write_run (s : Block ws t (StoredSource.width (width n p k))) (A D : ℕ)
    (hd : 0+t*StoredSource.width (width n p k) < 2^D)
    (ps : Code (Reg n p k)) (i : Word (bits t)) (hi : i.val+ps.length < t)
    (f : Files ws) (c : ℕ) :
    localRun A (write s ps i) f =
      ((),Function.update f s.slot (emit D ps ⟨f s.slot,i,c⟩).bank,
        (ps.length+1)*s.rate A) := by
  induction ps generalizing i f c with
  | nil =>
    have h : i.val < t := by simpa using hi
    have hb := (step hd i h (endWord (width n p k)) (f s.slot)).1
    simp only [write,dite_eq_left h,Block.put_run,emit,StoredSink.drain,finish,hb,
      List.length_nil,Nat.zero_add,Nat.one_mul]
  | cons op ps ih =>
    obtain ⟨j,g⟩ := op
    rw [List.length_cons] at hi
    have h : i.val < t := by omega
    let v := (pack j g).1
    let u := StoredSource.push D 0 t i v (f s.slot)
    let f' := Function.update f s.slot (MomentPacked.edit 0 (⟨i.val,h⟩ : Fin t) v (f s.slot))
    obtain ⟨hb,he,_⟩ := step hd i h v (f s.slot)
    have ht : u.2.1.val + ps.length < t := by dsimp only [u]; rw [he]; omega
    have hz := ih (i := u.2.1) (f := f') (c := c+(pack j g).2+u.2.2) ht
    rw [write,dite_eq_left h,chain_run,Block.put_run,StoredSink.emit_cons]
    change ( (localRun A (write s ps u.2.1) f').1,
      (localRun A (write s ps u.2.1) f').2.1,
      s.rate A + (localRun A (write s ps u.2.1) f').2.2 ) =
      ((),Function.update f s.slot
        (emit D ps ⟨u.1,u.2.1,c+(pack j g).2+u.2.2⟩).bank,
        (((j,g)::ps).length+1)*s.rate A)
    rw [hz]
    have hu : u.1 = MomentPacked.edit 0 (⟨i.val,h⟩ : Fin t) v (f s.slot) := hb
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [f',Function.update_self,Function.update_idem,hu]
    · rw [List.length_cons]
      ring

def source (n e p b r L B : ℕ) :
    Fin (StoredArena.lengths n e p b r L B).length := ⟨4,by change 4 < 8; decide⟩

def writer (e b r B : ℕ) (P : StoredJet.Program n p) (hk : P.k+1 ≤ L) :
    Block (StoredArena.lengths n e p b r L B) (L+1) (StoredSource.width (width n p P.k)) :=
  ⟨source n e p b r L B,StoredSink.fits n p hk⟩

theorem writer_run (A e b r B : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L)
    (f : Files (StoredArena.lengths n e p b r L B)) :
    let s := writer e b r B P hk
    localRun A (write s P.code (narrow (bits (L+1)) 0)) f =
      ((),Function.update f s.slot (StoredSink.prepare L P (f s.slot)).bank,
        (P.code.length+1)*s.rate A) := by
  have he : (narrow (bits (L+1)) 0).val = 0 := Arena.narrow_ok _ _ (by positivity)
  exact write_run (writer e b r B P hk) A (bits (capacity n p L))
    ((StoredSink.fits n p hk).trans_lt (lt_two_pow _)) P.code
    (narrow (bits (L+1)) 0) (by rw [he]; omega) f 0

end DyadicRank.StoredTranslate

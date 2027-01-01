import MathProofs.DyadicRank.StoredTransitScan
import MathProofs.DyadicRank.StoredTranslateWrite

/-! One physical copy from a live local image into an arbitrary
caller interval. Only a stop test on the fetched word can end a
well-framed transfer. No intermediate buffer of moved records. -/
noncomputable section
namespace DyadicRank.StoredTransit
open Arena (Word)
open Batch (bits lt_two_pow)
open StoredTranslate (Block chain chain_run)
open StoredReserve (Files Program localRun)
open StoredNumber (Reg width perm code encode_eq)
open StoredSource (Saved)
open StoredOffset (Frame)
open StoredPad (space)
open StoredSink (drain send pack_eq step)
open StoredBuild.Block (move moveGate)
open Cache.Slots.Deferred (advance advance_spec)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Tape (Code)
variable {ws : List ℕ} {m p k u h t r D b w : ℕ}

def pipe (src : Block ws r (StoredSource.width b)) (dst : Block ws t (StoredSource.width w))
    (d : Word w) : ℕ → Word (bits r) → Word (bits t) → Program ws Unit
  | 0, _, _ => .done ()
  | fuel+1, i, j =>
    if hi : i.val < r then
      chain (src.get ⟨i.val,hi⟩) fun v =>
        match convert d v with
        | none => .done ()
        | some x =>
          if hj : j.val < t then
            chain (dst.put ⟨j.val,hj⟩ x.1) fun _ =>
              pipe src dst d fuel (advance (bits r) i.val 1).1 (advance (bits t) j.val 1).1
          else .done ()
    else .done ()

set_option maxHeartbeats 2400000 in
theorem pipe_run (A n : ℕ) (a : Frame k (space m p u h))
    (src : Block ws r (StoredSource.width (width m p u)))
    (dst : Block ws t (StoredSource.width (width n p k))) (hd : src.slot ≠ dst.slot)
    (hb : 0+t*StoredSource.width (width n p k) < 2^D)
    (ps : Code (Reg m p u)) (f : Files ws) (i : Word (bits r)) (j : Word (bits t))
    (x : Bank) (c : ℕ) (hi : i.val+ps.length+1 = r) (hj : j.val+ps.length ≤ t)
    (hs : Saved 0 r (f src.slot) i.val (code (perm m p u) ps)) :
    localRun A (pipe src dst (origin n p k a.base) (ps.length+1) i j)
      (Function.update f dst.slot x) =
      ((),Function.update f dst.slot (drain D (move (dest n a) ps) ⟨x,j,c⟩).bank,
        (ps.length+1)*src.rate A+ps.length*dst.rate A) := by
  induction ps generalizing i j x c with
  | nil =>
    rw [List.length_nil] at hi
    have hr : i.val < r := by omega
    change StoredSource.Holds 0 r (f src.slot) i.val (StoredSource.endWord (width m p u)) at hs
    simp only [List.length_nil,pipe,dite_eq_left hr,chain_run,Block.get_run,
      Function.update_of_ne hd,hs hr,stop,localRun,move,List.map_nil,drain,
      Nat.add_zero,Nat.zero_add,Nat.one_mul,Nat.zero_mul]
  | cons op ps ih =>
    obtain ⟨v,g⟩ := op
    rw [List.length_cons] at hi hj
    have hr : i.val < r := by omega
    have ht : j.val < t := by omega
    change StoredSource.Holds 0 r (f src.slot) i.val (StoredSource.encode (perm m p u v)
      (StoredNumber.gate (perm m p u) g)) ∧
      Saved 0 r (f src.slot) (i.val+1) (code (perm m p u) ps) at hs
    let e := (advance (bits r) i.val 1).1
    have he : e.val = i.val+1 :=
      (advance_spec ((show i.val+1 ≤ r from hr).trans_lt (lt_two_pow r))).2
    let z := StoredNumber.encode (dest n a v) (moveGate (dest n a) g)
    let y := StoredSource.push D 0 t j z x
    obtain ⟨hx,hy,_⟩ := step hb j ht z x
    have hpos : y.2.1.val+ps.length ≤ t := by dsimp only [y]; rw [hy]; omega
    let cost := c+StoredSink.ports (moveGate (dest n a) g)*StoredNumber.labelFee n p k+y.2.2
    have hu := ih (i := e) (j := y.2.1) (x := y.1) (c := cost)
      (by rw [he]; omega) hpos (by rw [he]; exact hs.2)
    have hm : MomentPacked.edit 0 (⟨j.val,ht⟩ : Fin t) z x = y.1 := hx.symm
    rw [List.length_cons,pipe]
    simp only [dite_eq_left hr,chain_run,Block.get_run,Function.update_of_ne hd,
      hs.1 hr,← encode_eq,convert_eq,dite_eq_left ht,Block.put_run,
      Function.update_self,Function.update_idem]
    rw [hm]
    let run := localRun A (pipe src dst (origin n p k a.base) (ps.length+1) e y.2.1)
      (Function.update f dst.slot y.1)
    change (run.1,run.2.1,src.rate A+(dst.rate A+run.2.2)) =
      ((),Function.update f dst.slot (drain D (move (dest n a) ps)
        (send D (dest n a v) (moveGate (dest n a) g) ⟨x,j,c⟩)).bank,
        (ps.length+1+1)*src.rate A+(ps.length+1)*dst.rate A)
    dsimp only [run,send]
    rw [hu,pack_eq]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ring

end DyadicRank.StoredTransit

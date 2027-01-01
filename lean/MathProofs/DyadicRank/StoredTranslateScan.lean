import MathProofs.DyadicRank.StoredTranslateWrite

/-! The staging pass receives only the record bound and the minus-one
residue. Its branch, operands and literal bits come from span reads.
A halt is written into the frame bank at the same index as the stop. -/
noncomputable section
namespace DyadicRank.StoredTranslate
open Arena (Word)
open Batch (bits lt_two_pow)
open StoredReserve (Files Program localRun)
open StoredBatch.Packed (encode stride guard_eq)
open Tape (Code)
open Tape.Ram (addrBits halt Record SimpleCode instruction framePort)
open StoredSource (expand_end expand_gate width Saved)
open Cache.Slots.Deferred (advance advance_spec)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {ws : List ℕ} {m b B : ℕ} {I : Type} [Fintype I]

def scan (I : Type) [Fintype I] (src : Block ws m (width (addrBits I)))
    (dst : Block ws m (stride b (addrBits I))) (neg : Word b) :
    ℕ → Word (bits m) → Program ws Unit
  | 0, _ => .done ()
  | fuel+1, i =>
    if h : i.val < m then
      let j : Fin m := ⟨i.val,h⟩
      chain (src.get j) fun v =>
        match StoredSource.expand I neg v with
        | none => dst.put j (encode (halt I b))
        | some r =>
          chain (dst.put j (encode r)) fun _ =>
            scan I src dst neg fuel (advance (bits m) i.val 1).1
    else .done ()

theorem frame_edit (hb : 0+m*stride b (addrBits I) < 2^B)
    (i : Word (bits m)) (hi : i.val < m) (v : Record I b) (d : Bank) :
    (StoredBatch.Packed.replace B 0 m i v d).1 =
      MomentPacked.edit 0 (⟨i.val,hi⟩ : Fin m) (encode v) d := by
  simp only [StoredBatch.Packed.replace,guard_eq,MomentLink.pointer,dite_eq_left hi,
    MomentPacked.Cursor.set_eq ⟨i.val,hi⟩ (encode v) d hb]

set_option maxHeartbeats 1800000 in
theorem scan_run (src : Block ws m (width (addrBits I)))
    (dst : Block ws m (stride b (addrBits I))) (hd : src.slot ≠ dst.slot)
    (hb : 0+m*stride b (addrBits I) < 2^B) (A : ℕ) (neg : Word b)
    (ps : Code I) (i : Word (bits m)) (f : Files ws) (c : ℕ)
    (hm : i.val+ps.length+1 = m) (hs : Saved 0 m (f src.slot) i.val ps)
    (hp : SimpleCode ps) :
    localRun A (scan I src dst neg (ps.length+1) i) f =
      ((),Function.update f dst.slot (StoredStage.stream B 0 m neg ps i (f dst.slot) c).1,
        (ps.length+1)*(src.rate A + dst.rate A)) := by
  induction ps generalizing i f c with
  | nil =>
    rw [List.length_nil] at hm
    have hi : i.val < m := by omega
    rw [Saved] at hs
    simp only [List.length_nil,scan,dite_eq_left hi,chain_run,Block.get_run,
      hs hi,expand_end,Block.put_run,StoredStage.stream,frame_edit hb i hi,
      Nat.zero_add,Nat.one_mul]
  | cons op ps ih =>
    obtain ⟨j,g⟩ := op
    rw [List.length_cons] at hm
    have hi : i.val < m := by omega
    rw [Saved] at hs
    have hg : Tape.Ram.Simple g := hp (j,g) List.mem_cons_self
    let e := advance (bits m) i.val 1
    have he : e.1.val = i.val+1 := (advance_spec (L := bits m) (x := i.val) (y := 1)
      ((show i.val+1 ≤ m from hi).trans_lt (lt_two_pow m))).2
    let r := StoredBatch.Packed.replace B 0 m i (instruction neg j g) (f dst.slot)
    let f' := Function.update f dst.slot r.1
    let t := c+(framePort b (addrBits I) (bits m)+e.2+2)+r.2
    have hx : Saved 0 m (f' src.slot) e.1.val ps := by
      rw [he]
      simpa only [f',Function.update_of_ne hd] using hs.2
    have hz := ih (i := e.1) (f := f') (c := t) (by rw [he]; omega) hx
      (fun v hv => hp v (List.mem_cons_of_mem _ hv))
    have hr : MomentPacked.edit 0 (⟨i.val,hi⟩ : Fin m) (encode (instruction neg j g))
        (f dst.slot) = r.1 := (frame_edit hb i hi _ _).symm
    have hw : f' dst.slot = r.1 := by simp only [f',Function.update_self]
    rw [hw] at hz
    rw [List.length_cons,scan]
    simp only [dite_eq_left hi,chain_run,Block.get_run,
      hs.1 hi,expand_gate neg j g hg,Block.put_run,hr,StoredStage.stream]
    change ( (localRun A (scan I src dst neg (ps.length+1) e.1) f').1,
      (localRun A (scan I src dst neg (ps.length+1) e.1) f').2.1,
      src.rate A + (dst.rate A + (localRun A (scan I src dst neg (ps.length+1) e.1) f').2.2) ) =
      ((),Function.update f dst.slot (StoredStage.stream B 0 m neg ps e.1 r.1 t).1,
        (ps.length+1+1)*(src.rate A + dst.rate A))
    rw [hz]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [f',Function.update_idem]
    ring

end DyadicRank.StoredTranslate

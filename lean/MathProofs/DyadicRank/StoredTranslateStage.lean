import MathProofs.DyadicRank.StoredTranslateScan

/-! Match the scan used by numbered playback, including the two
literal signs. The logical code appears only in the certificate. -/
noncomputable section
namespace DyadicRank.StoredTranslate
open Arena (narrow narrow_ok)
open Batch (bits lt_two_pow)
open StoredReserve (Files Program localRun)
open StoredBatch.Packed (stride space)
open Tape (Code)
open Tape.Ram (addrBits SimpleCode prepareMinus)
open StoredSource (width Saved capacity)
open StoredNumber (Reg translated)
open StoredArena (lengths)
variable {ws : List ℕ} {m b B D n p L : ℕ} {I : Type} [Fintype I]

def stage (I : Type) [Fintype I] (src : Block ws m (width (addrBits I)))
    (dst : Block ws m (stride b (addrBits I))) (q : ℕ) :=
  scan I src dst (prepareMinus b q).1 m (narrow (bits m) 0)

theorem stage_run (src : Block ws m (width (addrBits I)))
    (dst : Block ws m (stride b (addrBits I))) (hd : src.slot ≠ dst.slot)
    (hs : 0+m*width (addrBits I) < 2^D) (hb : 0+m*stride b (addrBits I) < 2^B)
    (A q : ℕ) (ps : Code I) (f : Files ws) (hm : ps.length+1 = m)
    (hi : Saved 0 m (f src.slot) 0 ps) (hp : SimpleCode ps) :
    localRun A (stage I src dst q) f =
      ((),Function.update f dst.slot
        (StoredOnce.stage I D m q b B 0 (f src.slot) (f dst.slot)).1,
        m*(src.rate A + dst.rate A)) := by
  subst m
  let i := narrow (bits (ps.length+1)) 0
  have he : i.val = 0 := narrow_ok _ _ (by positivity)
  have hv := scan_run src dst hd hb A (prepareMinus b q).1 ps i f (prepareMinus b q).2
    (by rw [he,Nat.zero_add]) (by rw [he]; exact hi) hp
  rw [(StoredOnce.stage_eq q b B 0 ps hp hs hi (f dst.slot)).1]
  exact hv

def frames (n e p b r L B : ℕ) : Fin (lengths n e p b r L B).length :=
  ⟨6,by change 6 < 8; decide⟩

def reader (e b r B : ℕ) (P : StoredJet.Program n p) (hl : P.code.length ≤ L)
    (hk : P.k+1 ≤ L) :
    Block (lengths n e p b r L B) (P.code.length+1) (width (StoredNumber.width n p P.k)) :=
  ⟨source n e p b r L B,(StoredSource.fits P hl hk).1⟩

def target (e b r B : ℕ) (P : StoredJet.Program n p) (hl : P.code.length ≤ L)
    (hk : P.k+1 ≤ L) :
    Block (lengths n e p b r L B) (P.code.length+1) (stride b (StoredNumber.width n p P.k)) :=
  ⟨frames n e p b r L B,(StoredBatch.Packed.fits b P hl hk).1⟩

def load (e b r B q : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) : Program (lengths n e p b r L B) Unit :=
  let s := writer e b r B P hk
  chain (write s P.code (narrow (bits (L+1)) 0)) fun _ =>
    stage (Reg n p P.k) (reader e b r B P hl hk) (target e b r B P hl hk) q

def price (A n p k b m : ℕ) :=
  let a := StoredNumber.width n p k
  m*(2*StoredReserve.accessFee A 8 4 (width a) +
    StoredReserve.accessFee A 8 6 (stride b a))

set_option maxHeartbeats 2200000 in
theorem load_run (A e b r B q : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) (hp : SimpleCode P.code)
    (f : Files (lengths n e p b r L B))
    (hf : StoredSource.capacity n p L ≤ (f (source n e p b r L B)).size) :
    let s := source n e p b r L B
    let t := frames n e p b r L B
    let y := StoredSink.prepare L P (f s)
    let z := StoredOnce.stage (Reg n p P.k) (bits (capacity n p L)) y.pos.val q b
      (bits (space n p b L)) 0 y.bank (f t)
    localRun A (load e b r B q P hl hk) f =
      ((),Function.update (Function.update f s y.bank) t z.1,
        price A n p P.k b (P.code.length+1)) := by
  intro s t y z
  let f' := Function.update f s y.bank
  let u := reader e b r B P hl hk
  let v := target e b r B P hl hk
  have hst : s ≠ t := by intro h; have he : (4 : ℕ) = 6 := congrArg Fin.val h; omega
  have hu : f' u.slot = y.bank := by
    change Function.update f s y.bank s = _
    rw [Function.update_self]
  have hv : f' v.slot = f t := by
    change Function.update f s y.bank t = _
    rw [Function.update_of_ne (Ne.symm hst)]
  obtain ⟨_,hs,hm,_⟩ := StoredSink.prepare_spec P hl hk hf
  have hy : y.pos.val = P.code.length+1 := hm
  have ht := stage_run (I := Reg n p P.k) u v hst
    ((StoredSource.fits P hl hk).1.trans_lt (lt_two_pow _))
    ((StoredBatch.Packed.fits b P hl hk).1.trans_lt (lt_two_pow _))
    A q (translated P).code f' (congrArg Nat.succ (StoredNumber.length (StoredNumber.perm n p P.k) P.code))
    (by rw [hu]; exact hs) (StoredNumber.simple (StoredNumber.perm n p P.k) hp)
  rw [hu,hv] at ht
  dsimp only [z,load]
  rw [hy,chain_run,writer_run A e b r B P hl hk f]
  change ( (localRun A (stage (Reg n p P.k) u v q) f').1,
    (localRun A (stage (Reg n p P.k) u v q) f').2.1,
    (P.code.length+1)*(writer e b r B P hk).rate A +
      (localRun A (stage (Reg n p P.k) u v q) f').2.2 ) = _
  rw [ht]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (P.code.length+1)*u.rate A + (P.code.length+1)*(u.rate A + v.rate A) =
    (P.code.length+1)*(2*u.rate A + v.rate A)
  ring

end DyadicRank.StoredTranslate

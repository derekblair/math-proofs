import MathProofs.DyadicRank.StoredFinishPorts

/-! After the two sweeps the adjoints stay in span five. Replacing
a wide field of span seven cannot affect the next point. Neither
sweep changes the previous partial residues. -/
noncomputable section
namespace DyadicRank.StoredFinish
open StoredArena (lengths)
open StoredTranslate (Block uniform run point player source file)
open StoredReserve (accessFee)
open StoredBias (locate)
open Radix.PrimeTape (Entry)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b L l M : ℕ} {N : Route.Input n} {u : Bank}

def slots (n e p b r L B : ℕ) :
    Block (lengths n e p b r L B) ((2+p)*n) (StoredFast.oddWide 2 B) :=
  ⟨⟨7,by change 7 < 8; decide⟩,by rw [Nat.zero_add]; exact le_rfl⟩

def target (N : Route.Input n) (w : Rows n p) (j : Fin ((2+p)*n)) :=
  let i := (locate j).1
  entry N w i.1 i.2

def playback (e b r B l M : ℕ) (u : Bank) (q : Entry) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    Source (lengths n e p b r L B) ((2+p)*n) :=
  ⟨run e b r B q.val P hl hk (StoredPhysical.input n p P.k l M b q.val u),
   fun j => point e b r B l M q.val P hl hk u (locate j).1⟩

set_option maxHeartbeats 3600000 in
theorem playback_good (A e r B : ℕ) (w : Rows n p) (hw : ∀ i, Sieve.small M (w i))
    (hi : StoredTraffic.Image l M w u) (q : Entry) (hq : q.val ≤ 2^b)
    (P : StoredJet.Program n p) (hp : StoredPhysical.Valid N L q.val P) :
    Good (slots n e p b r L B) A (uniform A n p b L) (accessFee A 8 5 b) q.val
      (playback e b r B l M u q P hp.2.2.1 hp.2.2.2) (target N w) := by
  intro f hf
  let hl := hp.2.2.1
  let hk := hp.2.2.2
  let x := player e b r B P hl hk
  let s := source n e p b r L B
  let v := (slots n e p b r L B).slot
  let y := StoredSink.prepare L P (f s)
  let t := StoredPhysical.input n p P.k l M b q.val u
  let a := (f x.regs.slot,f x.tape.slot)
  let out := StoredPhysical.sweep b q.val L (P.code.length+1) t y.bank a
  let g := x.mount (Function.update f s y.bank) out.1 out.2.1
  have hs : StoredSource.capacity n p L ≤ (f s).size := (hf s).ge
  have ha : StoredFile.ready n p b L a := ⟨(hf x.regs.slot).ge,(hf x.tape.slot).ge⟩
  obtain ⟨_,hsaved,hm,_⟩ := StoredSink.prepare_spec P hl hk hs
  obtain ⟨_,_,hpin⟩ := StoredPhysical.good (N := N) (P := P) (L := L)
    w hw hi hsaved q hq hp a ha
  have hr := StoredTranslate.run_local A e b r B q.val P hl hk hp.2.1 t f hs
  dsimp only at hr
  rw [hm] at hr
  have h5 : v ≠ x.regs.slot := by intro h; have he : (7 : ℕ) = 5 := congrArg Fin.val h; omega
  have h6 : v ≠ x.tape.slot := by intro h; have he : (7 : ℕ) = 6 := congrArg Fin.val h; omega
  have h4 : v ≠ s := by intro h; have he : (7 : ℕ) = 4 := congrArg Fin.val h; omega
  refine ⟨g,hr.more (StoredTranslate.allowance_le A e b r B P hl hk),?_,?_⟩
  · change g v = f v
    simp only [g,StoredTranslate.Machine.mount,Function.update_of_ne h5,
      Function.update_of_ne h6,Function.update_of_ne h4]
  · intro d hd j
    let i := (locate j).1
    have hd' : d (file n e p b r L B) = out.1 :=
      (hd x.regs.slot h5.symm).trans (x.reg_at _ _ _)
    dsimp only [playback]
    rw [StoredTranslate.point_run,hd']
    exact Prod.ext (hpin i).1 rfl

def issue (e b r L B l M : ℕ) (u : Bank) (P : StoredJet.Family n p) (q : Entry) :
    Source (lengths n e p b r L B) ((2+p)*n) :=
  let v := P q
  if h : v.code.length ≤ L ∧ v.k+1 ≤ L then playback e b r B l M u q v h.1 h.2
  else ⟨.done (),fun _ => .done 0⟩

theorem issue_good (A e r B : ℕ) (w : Rows n p) (hw : ∀ i, Sieve.small M (w i))
    (hi : StoredTraffic.Image l M w u) (q : Entry) (hq : q.val ≤ 2^b)
    (P : StoredJet.Family n p) (hp : StoredPhysical.Valid N L q.val (P q)) :
    Good (slots n e p b r L B) A (uniform A n p b L) (accessFee A 8 5 b) q.val
      (issue e b r L B l M u P q) (target N w) := by
  simp only [issue,dite_eq_left hp.2.2]
  exact playback_good A e r B w hw hi q hq (P q) hp

end DyadicRank.StoredFinish

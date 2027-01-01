import MathProofs.DyadicRank.StoredTranslateLower

/-! Compose the two seeds and two sweeps for the numbered caller.
The second seed may overwrite all of the first file. The saved
frames, in the other span, survive this overwrite. -/
noncomputable section
namespace DyadicRank.StoredTranslate
open Arena (narrow)
open Batch (bits)
open StoredReserve (Files Program)
open StoredArena (lengths)
open StoredNumber (Reg Addr back hot)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p L : ℕ}

def player (e b r B : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    Machine (lengths n e p b r L B) (Reg n p P.k) (P.code.length+1) b :=
  ⟨registers e b r B P hl hk,target e b r B P hl hk,by
    intro h
    have he : (5 : ℕ) = 6 := congrArg Fin.val h
    omega⟩

def play (e b r B q : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) (u : Reg n p P.k → ℕ) :
    Program (lengths n e p b r L B) Unit :=
  let x := player e b r B P hl hk
  let m := P.code.length+1
  let N := Fintype.card (Reg n p P.k)
  chain (seed x.regs (fun j : Addr n p P.k => narrow b (u (back j).1)) N) fun _ =>
  chain (x.rise q m (narrow (bits m) 0)) fun i =>
  chain (seed x.regs (fun j : Addr n p P.k => narrow b (hot j).1) N) fun _ =>
    x.lower q (m+1) i

def cost (A e b r B : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :=
  let x := player e b r B P hl hk
  let m := P.code.length+1
  let set := Fintype.card (Reg n p P.k)*x.regs.rate A
  set + (m*x.forward A + (set + (m+1)*x.backward A))

set_option maxHeartbeats 2400000 in
theorem play_run (A e b r B q : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) (u : Reg n p P.k → ℕ)
    (f : Files (lengths n e p b r L B)) (a : Bank) :
    let x := player e b r B P hl hk
    let m := P.code.length+1
    let s := StoredNumber.init x.D b u (f x.regs.slot)
    let z := StoredFile.rise (Reg n p P.k) x.D 0 b q x.G 0 m m s.1 a (narrow (bits m) 0)
    let v := StoredNumber.reset n p P.k x.D b z.file
    let y := StoredFile.lower (Reg n p P.k) x.D 0 b q x.G 0 m z.bank (m+1) z.pos v.1
    Runs A (Function.update f x.tape.slot a) (play e b r B q P hl hk u)
      () (x.mount f y.1 z.bank) (cost A e b r B P hl hk) := by
  intro x m s z v y
  let N := Fintype.card (Reg n p P.k)
  let first := fun j : Addr n p P.k => narrow b (u (back j).1)
  let last := fun j : Addr n p P.k => narrow b (hot j).1
  have hi : Runs A (Function.update f x.tape.slot a) (seed x.regs first N)
      () (x.mount f s.1 a) (N*x.regs.rate A) := by
    refine ⟨_,le_rfl,?_⟩
    have h := init_run A e b r B P hl hk u (Function.update f x.tape.slot a)
    change StoredReserve.localRun A (seed x.regs first N) (Function.update f x.tape.slot a) =
      ((),Function.update (Function.update f x.tape.slot a) x.regs.slot
        (StoredNumber.init x.D b u ((Function.update f x.tape.slot a) x.regs.slot)).1,
        N*x.regs.rate A) at h
    rw [Function.update_of_ne x.apart] at h
    exact h
  have hr : Runs A (x.mount f z.file z.bank) (seed x.regs last N)
      () (x.mount f v.1 z.bank) (N*x.regs.rate A) := by
    refine ⟨_,le_rfl,?_⟩
    have h := reset_run A e b r B P hl hk (x.mount f z.file z.bank)
    change StoredReserve.localRun A (seed x.regs last N) (x.mount f z.file z.bank) =
      ((),Function.update (x.mount f z.file z.bank) x.regs.slot
        (StoredNumber.reset n p P.k x.D b (x.mount f z.file z.bank x.regs.slot)).1,
        N*x.regs.rate A) at h
    rw [Machine.reg_at] at h
    simpa only [Machine.mount,Function.update_idem] using h
  dsimp only [play,cost]
  refine Runs.thenDo hi ?_
  refine Runs.thenDo (x.rise_run A q f s.1 a m (narrow (bits m) 0)) ?_
  refine Runs.thenDo hr ?_
  exact x.lower_run A q f v.1 z.bank (m+1) z.pos

end DyadicRank.StoredTranslate

import MathProofs.DyadicRank.StoredSinkDriverFormula
import MathProofs.DyadicRank.StoredSinkCollision
import MathProofs.DyadicRank.StoredNetLink

/-! The caller routes every reference in a callee to its private
file. Only its initializer depends on the saved free rows. The
entire collision reduction shares a single final stop instruction. -/
noncomputable section
namespace DyadicRank.StoredSink.Driver
open Arena (narrow)
open Batch (bits)
open Tape (Formula)
open Tape.Formula (slot)
open StoredJet (Site Program)
open StoredNumber (Reg width)
open StoredSource (capacity)
open StoredPad (copyOut space port positions initRow)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n m p : ℕ} {I : Type}

def copy (i j : I) : Driver (copyOut i j) :=
  cons i (.const 1) (cons i (.mul i j) (nil _))

def call (h : ℕ) {P : Program m p} (v : Driver P.code)
    (f : Site m p → Formula (Site n p)) : Driver (StoredPad.call h P f).code :=
  let d := space m p P.k h
  let e : Reg m p P.k → Reg n p d := port (Site n p) d
  let tail := copy (slot (Site n p) d 0) (e (slot (Site m p) P.k 0))
  fill (initRow P.k f) (positions (Fintype.card (Reg m p P.k))) ((v.route e).append tail)

def reduce (a : Fin n) {P : Program (n+n) p} (v : Driver P.code) :
    Driver (StoredPad.reduce a P).code :=
  build p (Sieve.Pinned.middleInputs n p)
    (fun zs => StoredPad.call (StoredCut.grow p 2) P (StoredPad.inputs a zs))
    (fun zs => call (StoredCut.grow p 2) v (StoredPad.inputs a zs))

def wrap (a : Fin n) {P : Program (n+n) p} (v : Driver P.code) :
    Driver (StoredNet.wrap a P).1.code := by
  rw [StoredNet.wrap_eq]
  exact reduce a v

def close (L : ℕ) {P : Program n p} (v : Driver P.code) (d : Bank) : State (L+1) :=
  let A := bits (capacity n p L)
  let x : State (L+1) := ⟨d,narrow (bits (L+1)) 0,0⟩
  finish A (width n p P.k) (v.run A id x)

theorem close_eq (L : ℕ) {P : Program n p} (v : Driver P.code) (d : Bank) :
    close L v d = prepare L P d := by
  dsimp only [close]
  rw [v.sound,move_id]
  rfl

end DyadicRank.StoredSink.Driver

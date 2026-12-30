import MathProofs.DyadicRank.StoredDispatchOpen
import MathProofs.DyadicRank.StoredRelayPass
import MathProofs.DyadicRank.StoredBuildStrip

/-! After the last interpolation there is no live transform. Reuse its
prefix for one term. Preserve the tail of each bank across the entire call. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open Batch (bits)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n b r q : ℕ}

structure Work where
  main : Bank
  pointers : Bank

def square (b r : ℕ) := 2*r*(2*r*b)
def addr (b r : ℕ) := StoredHit.width b 0 0 (2*r)
def area (n b r : ℕ) := max (square b r) (n*b)

structure Ready (n b r : ℕ) (x : Work) : Prop where
  main : area n b r ≤ x.main.size
  pointers : 2*r*addr b r ≤ x.pointers.size

structure Kept (n b r : ℕ) (x y : Work) : Prop where
  main : Window 0 (area n b r) x.main y.main
  pointers : Window 0 (2*r*addr b r) x.pointers y.pointers

variable {x y z : Work}

theorem Kept.refl (n b r : ℕ) (x : Work) : Kept n b r x x :=
  ⟨Window.refl _ _ _,Window.refl _ _ _⟩

theorem Kept.trans (a : Kept n b r x y) (c : Kept n b r y z) : Kept n b r x z :=
  ⟨a.main.trans c.main,a.pointers.trans c.pointers⟩

theorem Ready.next (a : Ready n b r x) (h : Kept n b r x y) : Ready n b r y :=
  ⟨a.main.trans_eq h.main.size.symm,a.pointers.trans_eq h.pointers.size.symm⟩

def digits (I : Type) (b : ℕ) (w : Hier.Strip (Fin n) (ZMod q)) : StoredBuild.Col n I :=
  w.map fun a =>
    (fun x => StoredDigit.numeral b (a.1 x).val,fun y => StoredDigit.numeral b (a.2 y).val)

def relay (I : Type) (b : ℕ) (xs ys : List (Fin n))
    (w : Hier.Strip (Fin n) (ZMod q)) (x : Work) :=
  let z := StoredRelay.pass (bits (n*b)) b 0 xs ys w x.main
  (digits I b z.1,{x with main := z.2.1},z.2.2)

theorem relay_spec [Fact q.Prime] (I : Type) (hq : q ≤ 2^b)
    (N : Route.Input n) (xs ys : List (Fin n)) (hl : xs.length+ys.length ≤ n)
    (hx : Ready n b r x) :
    let w := StoredPivot.strip (ZMod q) N xs.toFinset ys.toFinset
    let z := relay I b xs ys w x
    z.1 = StoredBuild.factors I q b N xs.toFinset ys.toFinset ∧
      Kept n b r x z.2.1 ∧
      z.2.2 = w.length*((xs.length+ys.length)*StoredRelay.cost (bits (n*b)) b) := by
  have h := Nat.mul_le_mul_right b hl
  have hu : 0+(xs.length+ys.length)*b ≤ n*b := by rwa [Nat.zero_add]
  have ha := hu.trans (le_max_right (square b r) _)
  obtain ⟨he,hw,hc⟩ := StoredRelay.pass_spec hq N xs ys (ha.trans hx.main)
    (hu.trans_lt (Batch.lt_two_pow _))
  exact ⟨congrArg (digits I b) he,⟨hw.widen le_rfl ha,Window.refl _ _ _⟩,hc⟩

end DyadicRank.StoredDispatch

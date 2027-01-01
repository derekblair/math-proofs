import MathProofs.DyadicRank.StoredTrafficWalk

/-! Only one cumulative meter is needed. The reference frame's two
counters per slot are proof data. A transition computes its increment
from a zero-counter slot holding just the previous numerical value. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Radix.Joint (Frame Feed Slot Seed adjust update seed)
open Radix.PrimeTape (Entry)
open StoredJet (Site)
open StoredBias (locate indexCost)
open Arena (Word narrow)
variable {I W : Type} {n p : ℕ}

def bill [Fintype I] (s : Frame I W) :=
  s.openings+s.common+∑ i, ((s.slots i).queries+(s.slots i).columns)

def charge (a : Slot) := a.queries+a.columns

theorem adjust_charge (b k m q : ℕ) (c : Seed) (a : Slot) (y : ℕ × ℕ) :
    charge (adjust b k m q c a y) =
      charge a+charge (adjust b k m q c ⟨a.value,0,0⟩ y) := by
  dsimp only [adjust,charge]
  omega

theorem bill_update [Fintype I] (b k B : ℕ) (f : Feed I W) (q : Entry) (s : Frame I W) :
    let y := f q s.work
    let c := seed b k B s.modulus q.val
    let m := Wide.multiply k s.modulus (b+1) q.val
    bill (update b k B f q s) = bill s + y.opening + (c.columns+m.2) +
      ∑ i, charge (adjust b k s.modulus q.val c ⟨(s.slots i).value,0,0⟩ (y.point i)) := by
  have he (r : Frame I W) : bill r = r.openings+r.common+∑ i, charge (r.slots i) := rfl
  dsimp only
  rw [he,he]
  dsimp only [update]
  have hv (i : I) := adjust_charge b k s.modulus q.val (seed b k B s.modulus q.val)
    (s.slots i) ((f q s.work).point i)
  simp only [hv,Finset.sum_add_distrib]
  ac_rfl

def action (b k m q : ℕ) (c : Seed) (y : Site n p → ℕ × ℕ) :
    Action ((2+p)*n) k :=
  fun j x =>
    let i := locate j
    let v := adjust b k m q c ⟨x.val,0,0⟩ (y i.1)
    (narrow k v.value,i.2+charge v)

theorem tally (g : Site n p → ℕ) :
    (∑ j : Fin ((2+p)*n), ((locate j).2+g (locate j).1)) =
      (2+p)*n*indexCost n p + ∑ i, g i := by
  simp only [StoredBias.locate_fee,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  exact congrArg ((2+p)*n*indexCost n p + ·) (Equiv.sum_comp (StoredBias.order n p).symm g)

end DyadicRank.StoredTraffic

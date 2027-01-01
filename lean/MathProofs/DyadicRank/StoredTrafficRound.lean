import MathProofs.DyadicRank.StoredTrafficState

/-! A single shared modulus update and one in-place walk per prime.
Each site's increment consumes the current weight, adjoint and old
slot value. The client supplies bounds on the *new* values. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Arena (narrow narrow_ok)
open StoredJet (Site)
open StoredBias (locate)
open Radix.Joint (Frame Feed update seed adjust)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {W : Type} {n p k l t : ℕ} {a : Bank}

def step (l b k B : ℕ) (f : Feed (Site n p) W) (q : Entry) (u : State W k) : State W k :=
  let y := f q u.work
  let c := seed b k B u.modulus.val q.val
  let m := Wide.multiply k u.modulus.val (b+1) q.val
  let z := walk l (action b k u.modulus.val q.val c y.point) u.bank ((2+p)*n)
  ⟨narrow k m.1,z.1,y.work,u.fee+y.opening+(c.columns+m.2)+z.2⟩

set_option maxHeartbeats 1600000 in
theorem step_spec (b B : ℕ) (f : Feed (Site n p) W) (q : Entry)
    {u : State W k} {s : Frame (Site n p) W}
    (ha : l+(2+p)*n*k ≤ a.size) (hu : Holds l t a u s)
    (hm : (update b k B f q s).modulus < 2^k)
    (hx : ∀ i, ((update b k B f q s).slots i).value < 2^k) :
    Holds l (t+1) a (step l b k B f q u) (update b k B f q s) := by
  let c := seed b k B s.modulus q.val
  let y := f q s.work
  let g := action b k s.modulus q.val c y.point
  let r := fun i => charge (adjust b k s.modulus q.val c ⟨(s.slots i).value,0,0⟩ (y.point i))
  obtain ⟨hw,hv,hc⟩ := full g (ha.trans_eq hu.outer.size.symm)
  have he (j : Fin ((2+p)*n)) :
      g j (MomentPacked.view l ((2+p)*n) k u.bank j) =
        (narrow k ((update b k B f q s).slots (locate j).1).value,
          (locate j).2 + r (locate j).1) := by
    dsimp only [g,action]
    rewrite [hu.value]; rfl
  dsimp only [step]
  rw [hu.work,hu.modulus]
  refine ⟨hu.outer.trans hw,rfl,narrow_ok _ _ hm,fun j => ?_,?_⟩
  · exact (congrArg Fin.val ((hv j).trans (congrArg Prod.fst (he j)))).trans
      (narrow_ok _ _ (hx _))
  · have hz := tally r
    simp only [he,hz] at hc
    change u.fee + y.opening + (c.columns+(Wide.multiply k s.modulus (b+1) q.val).2) +
      (walk l g u.bank ((2+p)*n)).2 = _
    rw [bill_update,hu.fee,hc]
    dsimp only [roundFee,r,y,c]
    ring

end DyadicRank.StoredTraffic

import MathProofs.DyadicRank.MomentEmitSweep

/-! Reuse the same L+1 frames across all primes. Both register files
and both reads for each output use the smaller register address. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Batch (bits)
open Cache.Slots (transfer)
open Sieve Sieve.Pinned Tape.Ram
open MomentSingle (Expr Bank Agrees width slots setup coordinateFee coordinateFee_eq)
variable {n p b K L M : ℕ}

def feed (K L b M : ℕ) (f : Expr n p) (w : Rows n p) :
    Radix.Joint.Feed (Role p × Fin n) (Bank n K p b) :=
  fun q m =>
    let a := width n K p
    let z := convertWeight b q.val M w
    let y := sweep L q.val f (fun j => (z j).1) m
    let point := fun j =>
      let r := scale q.val y.1 j
      (r.1,(z j).2+r.2+2*transfer a b)
    ⟨point,2*slots n K p*transfer a b+y.2,y.1.mem⟩

set_option maxHeartbeats 800000 in
theorem feed_good {N : Route.Input n} {f : Expr n p} (ha : Agrees f N)
    (hs : SimpleFormula f) (hp : f.peak ≤ K) (hk : K ≤ L) (hl : f.size ≤ L)
    (w : Rows n p) (hw : ∀ j, small M (w j)) (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    Radix.Joint.Good (fun m : Bank n K p b => m.size = L+1) (feed K L b M f w)
      (fun j => entry N w j.1 j.2) (setup n L p b (width n L p) (bits (L+1)))
      (coordinateFee b (width n L p) (bits M)) q := by
  intro m hm
  let : Fact q.val.Prime := ⟨q.property⟩
  let x := weights (ZMod q.val) w
  have hx : (fun j => (convertWeight b q.val M w j).1) = Tape.Words.regs x :=
    funext fun j => congrArg Prod.fst (convertWeight_spec hq w hw j)
  obtain ⟨hy,hc⟩ := sweep_spec hq ha hs hp hl x (m := m) hm
  simp only [feed,hx]
  refine ⟨hy.1,(Nat.add_le_add_left hc _).trans (setup_le n p b _ hk),?_⟩
  rintro ⟨s,a⟩
  have hr := hy.scale_eq hq (s,a)
  have hv : ((circuit N p).all x).1 (s,a) = (entry N w s a : ZMod q.val) :=
    all_entries N w s a
  rw [hv] at hr
  have ht := congrArg₂ Nat.add (congrArg Prod.snd (convertWeight_spec hq w hw (s,a)))
    (congrArg Prod.snd hr)
  refine ⟨congrArg Prod.fst hr,?_⟩
  refine le_trans ?_ (MomentSingle.coordinateFee_mono (bits M) le_rfl (width_le n p hk))
  rw [coordinateFee_eq]
  exact Nat.add_le_add_right ht.le _

end DyadicRank.MomentEmit

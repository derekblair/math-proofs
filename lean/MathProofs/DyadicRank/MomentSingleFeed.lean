import MathProofs.DyadicRank.MomentSingleRun

/-! Convert each input once per prime. Charge two complete register file
writes, one program sweep and two word reads per output coordinate. -/
noncomputable section
namespace DyadicRank.MomentSingle
open Batch (bits)
open Sieve Sieve.Pinned Tape.Ram Cache.Slots
variable {n p b L M : ℕ}

def setup (n L p b a d : ℕ) := 2*slots n L p*transfer a b + body L b a d

def coordinateFee (b a u : ℕ) := 4*(b+1)*u + Bits.productCost b + 2*transfer a b

theorem coordinateFee_eq (b a M : ℕ) :
    coordinateFee b a (bits M) = pointLimit b M + 2*transfer a b := rfl

def feed (L b M : ℕ) (f : Expr n p) (w : Rows n p) :
    Radix.Joint.Feed (Role p × Fin n) (Bank n L p b) :=
  fun q m =>
    let a := width n L p
    let z := convertWeight b q.val M w
    let y := playOne L q.val f (fun j => (z j).1) m
    let point := fun j =>
      let r := scale q.val y.1 j
      (r.1,(z j).2+r.2+2*transfer a b)
    ⟨point,2*slots n L p*transfer a b+y.2,y.1.mem⟩

set_option maxHeartbeats 800000 in
theorem feed_good {N : Route.Input n} {f : Expr n p} (ha : Agrees f N)
    (hs : SimpleFormula f) (hl : f.size ≤ L) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    Radix.Joint.Good (fun m : Bank n L p b => m.size = L+1) (feed L b M f w)
      (fun j => entry N w j.1 j.2) (setup n L p b (width n L p) (bits (L+1)))
      (coordinateFee b (width n L p) (bits M)) q := by
  intro m hm
  let : Fact q.val.Prime := ⟨q.property⟩
  let x := weights (ZMod q.val) w
  have hx : (fun j => (convertWeight b q.val M w j).1) = Tape.Words.regs x :=
    funext fun j => congrArg Prod.fst (convertWeight_spec hq w hw j)
  obtain ⟨hy,hc⟩ := playOne_spec hq ha hs hl x (m := m) hm
  simp only [feed,hx,coordinateFee_eq]
  refine ⟨hy.1,Nat.add_le_add_left hc _,?_⟩
  rintro ⟨s,a⟩
  have hr := hy.scale_eq hq (s,a)
  have hv : ((circuit N p).all x).1 (s,a) = (entry N w s a : ZMod q.val) :=
    all_entries N w s a
  rw [hv] at hr
  have ht := congrArg₂ Nat.add (congrArg Prod.snd (convertWeight_spec hq w hw (s,a)))
    (congrArg Prod.snd hr)
  exact ⟨congrArg Prod.fst hr,Nat.add_le_add_right ht.le _⟩

end DyadicRank.MomentSingle

import MathProofs.DyadicRank.SegmentBounds
import MathProofs.DyadicRank.PairWords

/-! Supply one segmented sweep to the shared CRT. Keep the dirty frame
array as the workspace for the next prime. The file initialization
charge is for two full writes, including every unused scratch slot. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Tape.Ram Cache.Slots
variable {n p b M : ℕ}

def runSegments (N : Fin n → List (Fin n)) (p q : ℕ)
    (x : Role p × Fin n → ℕ) (m : PairStore n p b) :=
  series q (regWidth n p) (stackWidth n p) (pairFormula N p) (eligible N p).toList
    (beginRun x m)

theorem runSegments_spec {q : ℕ} [Fact q.Prime] (hq : q ≤ 2^b)
    (N : Fin n → List (Fin n)) (p : ℕ) (x : Role p × Fin n → ZMod q)
    {m : PairStore n p b} (hm : m.size = depthLimit n p) :
    let z := runSegments N p q (Tape.Words.regs x) m
    Ready (depthLimit n p) x ((circuit N p).all x).1 z.1 ∧ z.2 ≤ segmentFee b N p := by
  have h := gather_spec hq (regWidth n p) (stackWidth n p) (addresses n p).2
    (pairFormula N p) (eligible N p) (fun t _ => segment_dims N p t) x (m := m) hm
  exact ⟨h.1,h.2.trans_eq (segmentFee_eq b N p)⟩

theorem segment_space {q : ℕ} {x v : Role p × Fin n → ZMod q}
    {s : Work (Role p × Fin n) (3*p+1) b} (hs : Ready (depthLimit n p) x v s) :
    (s.primal.size+s.adj.size)*b + s.mem.size*frameBits b (addrBits (PairFile n p)) +
      stackWidth n p = segmentBits n p b := by
  obtain ⟨hp,ha,hm⟩ := hs.sizes
  have hc : s.primal.size = cells n p := hp.trans (by
    simp only [cells,Role,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin])
  rw [ha,hc,hm,addrBits_eq,segmentBits,two_mul]

def initFee (n p b : ℕ) := 2*cells n p*transfer (regWidth n p) b
def segmentOpening (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :=
  initFee n p b + segmentFee b N p
def segmentPoint (n p b M : ℕ) := pointLimit b M + 2*transfer (regWidth n p) b

abbrev PairSweep (n p b : ℕ) :=
  ℕ → (Role p × Fin n → ℕ) → PairStore n p b → Work (Role p × Fin n) (3*p+1) b × ℕ

/-- The conversion, final scaling and CRT boundary are common to both
instruction sources. Only the sweep and its common allowance vary. -/
def sweepFeed (b M : ℕ) (run : PairSweep n p b) (w : Rows n p) :
    Radix.Joint.Feed (Role p × Fin n) (PairStore n p b) :=
  fun q m =>
    let z := convertWeight b q.val M w
    let y := run q.val (fun j => (z j).1) m
    let point := fun j =>
      let a := scale q.val y.1 j
      (a.1,(z j).2+a.2+2*transfer (regWidth n p) b)
    ⟨point,initFee n p b+y.2,y.1.mem⟩

set_option maxHeartbeats 800000 in
theorem sweepFeed_good (N : Fin n → List (Fin n)) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (run : PairSweep n p b) (cap : ℕ)
    (hr : ∀ (x : Role p × Fin n → ZMod q.val) (m : PairStore n p b), m.size = depthLimit n p →
      let z := run q.val (Tape.Words.regs x) m
      Ready (depthLimit n p) x ((circuit N p).all x).1 z.1 ∧ z.2 ≤ cap) :
    Radix.Joint.Good (fun m : PairStore n p b => m.size = depthLimit n p) (sweepFeed b M run w)
      (fun j => entry N w j.1 j.2) (initFee n p b + cap) (segmentPoint n p b M) q := by
  intro m hm
  let : Fact q.val.Prime := ⟨q.property⟩
  let x := weights (ZMod q.val) w
  have hx : (fun j => (convertWeight b q.val M w j).1) = Tape.Words.regs x :=
    funext fun j => congrArg Prod.fst (convertWeight_spec hq w hw j)
  obtain ⟨hs,hc⟩ := hr x m hm
  simp only [sweepFeed,hx]
  refine ⟨hs.1,Nat.add_le_add_left hc _,?_⟩
  rintro ⟨s,a⟩
  have h := hs.scale_eq hq (s,a)
  have hv : ((circuit N p).all x).1 (s,a) = (entry N w s a : ZMod q.val) :=
    all_entries N w s a
  rw [hv] at h
  have ht := congrArg₂ Nat.add (congrArg Prod.snd (convertWeight_spec hq w hw (s,a)))
    (congrArg Prod.snd h)
  exact ⟨congrArg Prod.fst h,Nat.add_le_add_right ht.le _⟩

def segmentFeed (b M : ℕ) (N : Fin n → List (Fin n)) (w : Rows n p) :=
  sweepFeed b M (runSegments N p) w

set_option maxHeartbeats 800000 in
theorem segmentFeed_good (N : Fin n → List (Fin n)) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    Radix.Joint.Good (fun m : PairStore n p b => m.size = depthLimit n p) (segmentFeed b M N w)
      (fun j => entry N w j.1 j.2) (segmentOpening b N p) (segmentPoint n p b M) q := by
  let : Fact q.val.Prime := ⟨q.property⟩
  exact sweepFeed_good N w hw q hq (runSegments N p) (segmentFee b N p)
    (fun x m hm => runSegments_spec hq N p x (m := m) hm)

end DyadicRank.Sieve.Pinned

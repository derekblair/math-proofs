import MathProofs.DyadicRank.PackedCursor
import MathProofs.DyadicRank.TemplateSweep

/-! Transfer the full work state, including the used frame array.
The packed reader's measured fees enter the common opening of each
prime directly. There is no subsequent charge per output coordinate. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Packed
open Template Tape.Ram
open Arena (narrow narrow_ok)
open Route (Input)
variable {n p b M : ℕ} {N : Input n} {js : List (Job n)} {a : Table n}

/-- The stop word governs access. The fuel is for totality alone. -/
def passFrom (b : ℕ) (code : List (Block p)) (a : Table n)
    (i : Arena.Word (headWidth n)) (lo : Arena.Word (dataWidth n))
    (stop : Arena.Word (headWidth n)) (fuel : ℕ) : PairSweep n p b :=
  fun q x m =>
    let neg := prepareMinus b q
    walk q (stackWidth n p) neg.1 code a stop fuel i lo (beginRun x m) neg.2

def passTo (b : ℕ) (code : List (Block p)) (a : Table n)
    (stop : Arena.Word (headWidth n)) (fuel : ℕ) : PairSweep n p b :=
  passFrom b code a (narrow _ 0) (narrow _ 0) stop fuel

def pass (b : ℕ) (code : List (Block p)) (a : Table n) : PairSweep n p b :=
  passTo b code a (narrow _ a.headers.size) (a.headers.size+1)

theorem pass_eq (ha : Holds a js) (code : List (Block p)) (q : ℕ)
    (x : InputId n p → ℕ) (m : PairStore n p b) :
    let u := sweepJobs b code (js.map turn) q x m
    pass b code a q x m = (u.1,u.2+passCost n code js.length (contents js).length) := by
  have fit := ha.heads.1
  rw [zero_add,directory_length] at fit
  have hz := narrow_ok (headWidth n) 0 (by positivity)
  have hd := narrow_ok (dataWidth n) 0 (by positivity)
  exact walk_spec q (stackWidth n p) (prepareMinus b q).1 code a
    (narrow (headWidth n) a.headers.size) js (a.headers.size+1)
    (narrow _ 0) (narrow _ 0) (beginRun x m) (prepareMinus b q).2
    (by rw [hz,hd]; exact ha.heads) (by rw [hd]; exact ha.data)
    (by rw [ha.jobs,hz,zero_add]; exact narrow_ok _ _ fit)
    (by rw [ha.jobs]; exact Nat.lt_succ_self _)

def runCost (b : ℕ) (N : Input n) (p : ℕ) :=
  b+2+programBody b N p + passCost n (program p) (eligible N p).card (imageCount N p)

/-- The absolute lower bounds need not be zero. Only the live
segments and the stop word enter the comparison. -/
theorem passFrom_eq (t : Table n) (i : Arena.Word (headWidth n)) (lo : Arena.Word (dataWidth n))
    (stop : Arena.Word (headWidth n))
    (hh : Cache.Slots.Deferred.Segment (headWidth n) t.headers i.val (directory lo.val js))
    (hd : Cache.Slots.Deferred.Segment (dataWidth n) t.images lo.val (contents js))
    (he : stop.val = i.val+js.length) (ha : Holds a js) (b : ℕ) :
    (fun code : List (Block p) => passFrom b code t i lo stop (stop.val+1)) =
      fun code => pass b code a := by
  funext code q x m
  change passFrom b code t i lo stop (stop.val+1) q x m = pass b code a q x m
  rw [pass_eq ha]
  exact walk_spec q (stackWidth n p) (prepareMinus b q).1 code t
    stop js (stop.val+1) i lo (beginRun x m) (prepareMinus b q).2 hh hd he (by omega)

theorem passTo_eq (t : Table n) (stop : Arena.Word (headWidth n))
    (hh : Cache.Slots.Deferred.Segment (headWidth n) t.headers 0 (directory 0 js))
    (hd : Cache.Slots.Deferred.Segment (dataWidth n) t.images 0 (contents js))
    (he : stop.val = js.length) (ha : Holds a js) (b : ℕ) :
    (fun code : List (Block p) => passTo b code t stop (stop.val+1)) =
      fun code => pass b code a := by
  have hz := narrow_ok (headWidth n) 0 (by positivity)
  have hu := narrow_ok (dataWidth n) 0 (by positivity)
  exact passFrom_eq (p := p) (js := js) t (narrow _ 0) (narrow _ 0) stop
    (by rw [hz,hu]; exact hh) (by rw [hu]; exact hd)
    (by rw [hz,zero_add,he]) ha b

theorem pass_spec (h : Covers N p js) (ha : Holds a js) {q : ℕ} [Fact q.Prime]
    (hq : q ≤ 2^b) (x : InputId n p → ZMod q) {m : PairStore n p b}
    (hm : m.size = programDepth N p) :
    let z := pass b (program p) a q (Tape.Words.regs x) m
    Ready (programDepth N p) x ((circuit N p).all x).1 z.1 ∧ z.2 ≤ runCost b N p := by
  obtain ⟨hs,hc⟩ := sweepJobs_spec h hq x hm
  rw [pass_eq ha,h.count,contents_eq h]
  exact ⟨hs,Nat.add_le_add_right hc _⟩

theorem pass_good (h : Covers N p js) (ha : Holds a js) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    Radix.Joint.Good (fun m : PairStore n p b => m.size = programDepth N p)
      (sweepFeed b M (pass b (program p) a) w) (fun j => entry N w j.1 j.2)
      (initFee n p b + runCost b N p) (segmentPoint n p b M) q := by
  let : Fact q.val.Prime := ⟨q.property⟩
  exact sweepFeed_good N w hw q hq (pass b (program p) a) (programDepth N p)
    (runCost b N p) (fun x m hm => pass_spec h ha hq x (m := m) hm)

end DyadicRank.Sieve.Pinned.Discovery.Packed

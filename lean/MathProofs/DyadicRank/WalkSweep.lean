import MathProofs.DyadicRank.WalkLayout

/-! Feed every prime from the same discovered forest. The proof transfers
the accumulated adjoints, without requiring equality of intermediate files. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery
open Tape.Ram
open Route (Input)
variable {n p b M : ℕ} {N : Input n} {js : List (Job n)}

def price (b : ℕ) (f : Expr n p) :=
  let a := addrBits (PairFile n p)
  let L := stackWidth n p
  f.size * deliveredRate b a L + boundary b a L

theorem Covers.body (h : Covers N p js) (b : ℕ) :
    ((trees p js).map fun f => price b f + 1).sum + 1 = programBody b N p := by
  have he := h.fold (fun f => price b f + 1) (by
    intro a c hac
    simp only [price,hac.length])
  exact (congrArg (· + 1) he).trans (programBody_eq b N p)

def sweep (b : ℕ) (fs : List (Expr n p)) : PairSweep n p b :=
  fun q x m =>
    let z := prepareMinus b q
    let u := runParts (fun f => deliver q (stackWidth n p) z.1 f) fs (beginRun x m)
    (u.1,z.2+u.2)

set_option maxHeartbeats 800000 in
theorem Covers.sweep_spec (h : Covers N p js) {q : ℕ} [Fact q.Prime] (hq : q ≤ 2^b)
    (x : Role p × Fin n → ZMod q) {m : PairStore n p b} (hm : m.size = programDepth N p) :
    let z := sweep b (trees p js) q (Tape.Words.regs x) m
    Ready (programDepth N p) x ((circuit N p).all x).1 z.1 ∧
      z.2 ≤ b+2+programBody b N p := by
  have hd := (programDepth_le N p).trans_lt (addresses n p).2
  have hn := prepareMinus_spec hq
  let step := fun f : Expr n p =>
    deliver (k := 3*p+1) q (stackWidth n p) (prepareMinus b q).1 f
  have hf (f : Expr n p) (ht : f ∈ trees p js) :
      AddsPart (programDepth N p) x f (step f) (price b f) := by
    obtain ⟨hk,hl,ha⟩ := h.bounds f ht
    intro v s hs
    exact deliver_spec hq hn.1 (stackWidth n p) hd f hk hl (simple_emit _ _ _ ha) hs
  obtain ⟨hu,hc⟩ := runParts_spec id step (price b) (trees p js) hf
    (beginRun_spec hq x (m := m) hm)
  have hv : ((circuit N p).all x).1 =
      fun i => 0 + (Tape.Formula.value (Tape.jet x (Tape.mark x i))
        (Tape.Formula.collect id (trees p js))).snd := by
    funext i
    rw [Tape.Formula.all_eq,zero_add,h.value]
  rw [hv]
  exact ⟨hu,Nat.add_le_add hn.2.le (hc.trans_eq (h.body b))⟩

theorem Covers.feed (h : Covers N p js) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    Radix.Joint.Good (fun m : PairStore n p b => m.size = programDepth N p)
      (sweepFeed b M (sweep b (trees p js)) w) (fun j => entry N w j.1 j.2)
      (programOpening b N p) (segmentPoint n p b M) q := by
  let : Fact q.val.Prime := ⟨q.property⟩
  exact sweepFeed_good N w hw q hq (sweep b (trees p js)) (programDepth N p)
    (b+2+programBody b N p) (fun x m hm => h.sweep_spec hq x (m := m) hm)

end DyadicRank.Sieve.Pinned.Discovery

import HasseAntichainClock
import HasseRecovery

/-! Compute the word from the actual retained points on an empty core.
Keep the factorial division at each sample and the unreduced signed
cross products in the final division. No constant term is supplied. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT _root_.HasseCounting.Stack.Lagrange
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def twoSample (n t : ℕ) : ℤ :=
  PointEval.Two.numerator (PointEval.Two.entries t) n / (n.factorial : ℤ)

/-- The sweep takes the last point first and pushes its result.
The outer Lagrange loop therefore reads the original point order. -/
def twoRecords (n : ℕ) (ts : List ℕ) : List ℤ :=
  (ts.reverse.map (twoSample n)).reverse

theorem two_record (I : Input) (h : (Exec.core I).length = 0) (j i : ℕ)
    (hi : i < (Reader.retained I).length) :
    (twoRecords I.n (Reader.retained I)).getD i 0 = (Reader.value I j i).num := by
  have order : Points.order I j = [] :=
    List.length_eq_zero_iff.mp ((Points.pick_length I j).trans h)
  have node : Reader.sample I i = (Reader.retained I)[i] := by
    rw [Reader.sample, List.getD_eq_getElem _ _ hi]
  have mem : Reader.sample I i ∈ Reader.retained I := by
    rw [node]
    exact List.getElem_mem hi
  have len : i < ((Reader.retained I).map (twoSample I.n)).length := by
    simpa only [List.length_map] using hi
  rw [twoRecords, List.map_reverse, List.reverse_reverse, List.getD_eq_getElem _ _ len,
    List.getElem_map, ← node]
  change twoSample I.n (Reader.sample I i) = numerator I j (Reader.sample I i)
  have nz : (I.n.factorial : ℤ) ≠ 0 := by positivity
  rw [twoSample, empty_numerator I j _ order mem, Int.mul_ediv_cancel _ nz]

def entryPair (n : ℕ) (ts : List ℕ) : ℤ × ℤ :=
  let t := fun i => ts.getD i 0
  let records := twoRecords n ts
  let a := fun i => records.getD i 0
  (lagAccN t a 1 ts.length ts.length, lagAccD t a 1 ts.length ts.length)

def pairTicks (k W w : ℕ) (v : ℤ × ℤ) :=
  closedTicks k W w (decide (v.1 < 0)) (decide (v.2 < 0))

/-- Certify divisibility, the quotient and the cost of the sign passes
for the two integers actually computed by the replay. -/
theorem entry_pair (I : Input) (h : (Exec.core I).length = 0) (j : ℕ)
    (valid : Loop.valid I j = true) :
    let v := entryPair I.n (Reader.retained I)
    let k := (Reader.retained I).length
    let W := Reader.pairWidth 0 I.n
    let w := Points.interpWidth I.n
    v.2 ≠ 0 ∧ v.2 ∣ v.1 ∧ (v.1/v.2).toNat = Cons.interpNat (Points.order I j) ∧
      pairTicks k W w v = positiveTicks k W w := by
  let a := fun i => (twoRecords I.n (Reader.retained I)).getD i 0
  let k := (Reader.retained I).length
  let x := Cons.interpNat (Points.order I j)
  have inj : ∀ i < k, ∀ l < k, Reader.sample I i = Reader.sample I l → i = l :=
    fun _ hi _ hl => Reader.point_inj hi hl
  have value : lagrange (Reader.sample I) a 1 k = (x : ℚ) := by
    refine Eq.trans ?_ ((stage pairedPrograms).recovery I j)
    change lagrange (Reader.sample I) a 1 k =
      lagrange (Reader.sample I) (fun i => (Reader.value I j i).num) 1 k
    unfold lagrange
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [show a i = (Reader.value I j i).num from two_record I h j i (Finset.mem_range.mp hi)]
  obtain ⟨ratio, nz⟩ := lagAcc_value (Reader.sample I) a (one_ne_zero : (1 : ℤ) ≠ 0)
    k (fun _ hi => lagDen_ne_zero inj hi) k le_rfl
  obtain ⟨dvd, result⟩ := restore nz (ratio.trans value)
  have wide := Reader.width_output 0 I.n
  have hp := (Points.interpWidth_pos I.n).trans wide
  have pos : 0 < (x : ℤ) := by exact_mod_cast Points.interpNat_pos I j valid
  refine ⟨nz, dvd, result, ?_⟩
  dsimp only [pairTicks, entryPair]
  rw [← lagrangeTicks_closed _ _ _ _ _ hp wide]
  exact positiveTicks_exact (Reader.sample I) a k _ _ inj hp wide pos
    (by rw [Int.cast_natCast]; exact value)

end HasseCounting.Stack.SampleSweep.Segment

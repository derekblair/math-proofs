import URMPostorderShuttleJobs
import URMPostorderStackBest
import URMPostorderStackPeak

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

open URMTreewidth Pins

/-- One file read and rewrite per pending job plus the program,
registers and stacks of an active sweep. Allow both endpoint
sweeps at every node, including vertices and leaves. -/
def slotCharge (s : Source) :=
  Pending.charge s + workspace s.p (s.t+1) +
    2*s.td.nodeCount*(code s.p (s.t+1)).length

theorem slot_bound (s : Source) : slotCharge s ≤ 50*(sourceBits s).length^4 := by
  let i := (sourceBits s).length
  have low : s.p+s.t+s.w+s.td.nodeCount+s.rows.length+5 ≤ i := source_lower s
  have b : s.t+1 ≤ i := by omega
  have table := Nat.mul_le_mul b (show 1+s.p ≤ i by omega)
  have ops := Nat.mul_le_mul b (show 4*s.p+6 ≤ 4*i by omega)
  rw [show i*(4*i) = 4*i^2 by ring] at ops
  have time := Nat.mul_le_mul (show 2*s.td.nodeCount ≤ 2*i by omega) ops
  rw [show 2*i*(4*i^2) = 8*i^3 by ring] at time
  have sqr : i ≤ i^2 := by rw [sq]; exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have sq4 : i^2 ≤ i^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have cube : i^3 ≤ i^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have bd : Pending.charge s ≤ 27*i^4 := Pending.charge_le s
  rw [slotCharge,workspace,clocks]
  rw [← sq] at table
  change _ ≤ 50*i^4
  omega

def expansion (s : Source) :=
  let b := s.t+1
  let d := s.td.nodeCount
  let y := resident b d s.w
  (Stream.program b d s.w).length + (16*y+3) + 2*y + cacheBits b

theorem expansion_bound (s : Source) :
    expansion s ≤ 21*coldBound s.t (sourceBits s).length + 3 := by
  let i := (sourceBits s).length
  let y := resident (s.t+1) s.td.nodeCount s.w
  have low := source_lower s
  have small : s.td.nodeCount + s.w + 2 ≤ i := by unfold i; omega
  have lim : y ≤ coldBound s.t i := by
    refine (resident_le _ _ _).trans ?_
    exact (Nat.mul_le_mul_left (2^((attemptBits (s.t+1)+4)*40))
      (Nat.pow_le_pow_left small 40)).trans
        (le_mul_of_one_le_left (Nat.zero_le _) (by decide : 1 ≤ 167))
  have keys : cacheBits (s.t+1) ≤ y := (cache_le _).trans (compactBits_le _ _ _)
  have steps : (Stream.program (s.t+1) s.td.nodeCount s.w).length ≤ 2*y :=
    (Stream.expansion_budget _ _ _ (false,false,false)).1
  change (Stream.program (s.t+1) s.td.nodeCount s.w).length + (16*y+3) + 2*y + cacheBits (s.t+1) ≤
    21*coldBound s.t i + 3
  omega


def compile (s : Source) : Option Artifact := do
  let b := s.t+1
  let job := cached b
  let program ← spool b s.td.nodeCount s.w ((compactCodec b).write job.out)
  let (_,xs) ← pump s.td.nodeCount s.td.nodeCount (Pending.file (Pending.beginWith s.td s.t))
  let tape := route s.rows xs
  some ⟨program ++ (commandCodec b s.w).series tape.bits,
    job.trials,s.td.nodeCount,tape.gates⟩

def evaluate (s : Source) : Option Reading := do
  let z ← compile s
  let (r,_) ← boot (s.t+1) s.td.nodeCount s.w z.program
  some (receipt (sourceBits s).length z r)

def driver (bits : List Bool) : Option (Reading × List Bool) := do
  let (g,tail) ← Packet.read bits
  let r ← evaluate g.optimal
  some (r,tail)

theorem compile_eq {s : Source} {G : SimpleGraph (BitVec s.p)} {a : Input (BitVec s.p)}
    (h : Admissible s G a) : compile s = Pending.compile s := by
  simp only [compile,Pending.compile,done h.valid,Pending.run_start h.valid]

variable {g : Packet} {G : SimpleGraph (BitVec g.p)} {a : Input (BitVec g.p)}

theorem driver_eq (h : g.Exact G a) (tail : List Bool) :
    driver (g.bits ++ tail) = Packet.searchStack (g.bits ++ tail) := by
  have eq := assemble_boot h.optimal []
  simp only [List.append_nil] at eq
  simp only [driver,evaluate,Packet.searchStack,Packet.read_bits,Pending.driver,readSource_bits,
    Option.bind_eq_bind,Option.bind_some,compile_eq h.optimal,Pending.compile_eq h.optimal,eq]

def total (s : Source) (r : Reading) := r.total + slotCharge s + expansion s

theorem total_le {s : Source} {r : Reading} {t i : ℕ}
    (h : r.total ≤ coldBound s.t (sourceBits s).length)
    (width : s.t ≤ t) (len : (sourceBits s).length ≤ i) :
    total s r ≤ 22*coldBound t i + 50*i^4 + 3 := by
  have bound := coldBound_mono width len
  have ops := (slot_bound s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len _))
  have gen := expansion_bound s
  unfold total
  omega


/-- The same run works for every competing width. The charge is for
the solver after selection. The exact candidate count describes the
separate exhaustive phase, including the empty file. -/
theorem driver_histogram (h : g.Exact G a)
    (req : (↑a.required : Set (Sym2 (BitVec g.p))) ⊆ G.edgeSet) :
    let s := g.optimal
    let m := g.rows.length
    (Shape.candidates g.edges).length = Nat.factorial m * (2^m * catalan (m-1)) ∧
    s.td.RootValid G s.t ∧ s.td.nodeCount ≤ 1 + 5*m + (m-1)*(s.t+3) ∧
    ∃ r : Reading, ∃ z : Answer,
      (∀ tail, driver (g.bits ++ tail) = some (r,tail)) ∧
      (∀ tail, readReply (s.t+1) s.td.nodeCount g.w (r.reply ++ tail) = some (z,tail)) ∧
      Histogram G a z ∧
      ∀ t (td : NiceTD (BitVec g.p)), td.RootValid G t →
        let i := (t+13)*g.bits.length
        s.t ≤ t ∧ (sourceBits s).length ≤ i ∧
          total s r ≤ 22*coldBound t i + 50*i^4 + 3 := by
  intro s m
  obtain ⟨r,z,run',read,hist,bd⟩ := cold_histogram h.optimal req
  refine ⟨?_,h.optimal.valid,h.linear,r,z,?_,read,hist,?_⟩
  · rw [Shape.candidates_length,Packet.edges,List.length_map,Packet.pairs,List.length_map]
  · intro tail
    rw [driver_eq h,Packet.searchStack_eq h,Packet.search,Packet.read_bits]
    exact run' tail
  · intro t td ok i
    have width := h.minimum ok
    have le : (sourceBits s).length ≤ i := h.linear_size.trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right width _))
    exact ⟨width,le,total_le bd width le⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.slot_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.expansion_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.compile_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.driver
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.driver_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.total_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shuttle.driver_histogram

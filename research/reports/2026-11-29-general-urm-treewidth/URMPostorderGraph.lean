import URMPostorderCache
import URMPostorderWiden
import URMPostorderScan
import URMPostorderThin

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

open URMTreewidth

/-- Execute the straight-line expansion with empty output. The
receiver can read that tape in reverse. -/
def spool (b d w : ℕ) (input : List Bool) : Option (List Bool) :=
  (Stream.run (Stream.program b d w) (input,[],false,false,false)).map
    fun p => p.2.1.reverse

theorem spool_eq (b d w : ℕ) :
    spool b d w (compactFile b) = some ((header b d w).write (factory b d w).out) := by
  obtain ⟨s,h⟩ := Stream.expand_file b d w [] [] (false,false,false)
  simp only [List.append_nil] at h
  rw [spool,h,Option.map_some,List.reverse_reverse]

def streamed (s : Source) : Option Artifact := do
  let b := s.t+1
  let job := cached b
  let program ← spool b s.td.nodeCount s.w ((compactCodec b).write job.out)
  let p := plan s.td (fun _ => (0 : Fin b))
  let tape := route s.rows (p.emit [])
  some ⟨program ++ (commandCodec b s.w).series tape.bits,
    job.trials,p.visits,tape.gates⟩

theorem streamed_eq (s : Source) : streamed s = some (assemble s) := by
  simp only [streamed,cached_eq,← compactFile.eq_def,spool_eq,Option.bind_eq_bind,Option.bind_some,
    compact_trials (s.t+1) s.td.nodeCount s.w]
  rfl

/-- The standalone graph driver reuses the program loader. In
particular no function supplied by a proof enters this definition. -/
def graph (bits : List Bool) : Option (Reading × List Bool) := do
  let (g,tail) ← Packet.read bits
  let s := Frontier.prepare g
  let z ← streamed s
  let (r,_) ← boot (s.t+1) s.td.nodeCount s.w z.program
  some (receipt (sourceBits s).length z r,tail)

variable {g : Packet} {G : SimpleGraph (BitVec g.p)} {a : Input (BitVec g.p)}

theorem graph_eq (h : g.Exact G a) (tail : List Bool) :
    graph (g.bits ++ tail) = cold (sourceBits g.source ++ tail) := by
  simp only [graph,Packet.read_bits,Option.bind_eq_bind,Option.bind_some,
    Frontier.prepare_eq h,streamed_eq,cold,readSource_bits,List.length_append,
    Nat.add_sub_cancel]
  rw [Frontier.prepare_eq h]
  cases boot (g.source.t+1) g.source.td.nodeCount g.source.w (assemble g.source).program <;> rfl

namespace Packet

/-- Additional charges for graph files and expansion. Reserve the graph
file, two transfers per bit and all scan outputs, the expansion code,
registers, tapes, address cache, and two further header transfers for reversal. -/
def extra (g : Packet) :=
  let s := g.source
  let b := s.t+1
  let d := s.td.nodeCount
  let y := resident b d s.w
  3*g.bits.length + 2*(Frontier.scan [] g.pairs).gates +
    (Stream.program b d s.w).length + (16*y+3) + 2*y + cacheBits b

def budget (g : Packet) :=
  let n := g.bits.length
  22*coldBound g.source.t (40*n^2) + 150*n^3

theorem scan_le (g : Packet) : (Frontier.scan [] g.pairs).gates ≤ 72*g.bits.length^3 := by
  rw [Frontier.scan_cost,List.length_nil,zero_add,pairs,List.length_map]
  let i := g.bits.length
  have sz : i = _ := size g
  have len : g.rows.length ≤ i := by omega
  have past : 2*(g.rows.length-1) ≤ 2*i := by omega
  have cmp : 32*g.p+4 ≤ 36*i := by omega
  exact (Nat.mul_le_mul len (Nat.mul_le_mul past cmp)).trans
    (by change i * (2*i*(36*i)) ≤ 72*i^3; ring_nf; exact le_rfl)

theorem budget_le {r : Reading}
    (hr : r.total ≤ coldBound g.source.t (sourceBits g.source).length) :
    r.total + g.extra ≤ g.budget := by
  let s := g.source
  let n := g.bits.length
  let m := 40*n^2
  let z := coldBound s.t m
  have sz : n = _ := size g
  have low := source_lower s
  have high : (sourceBits s).length ≤ m := source_size g
  have small : s.td.nodeCount + s.w + 2 ≤ m := by omega
  have bound : r.total ≤ z := hr.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)))
  let y := resident (s.t+1) s.td.nodeCount s.w
  have resident' : y ≤ z := by
    refine (resident_le _ _ _).trans ?_
    exact (Nat.mul_le_mul_left (2^((attemptBits (s.t+1)+4)*40))
      (Nat.pow_le_pow_left small 40)).trans
        (le_mul_of_one_le_left (Nat.zero_le _) (by decide : 1 ≤ 167))
  have keys : cacheBits (s.t+1) ≤ y := (cache_le _).trans (compactBits_le _ _ _)
  have time : (Stream.program (s.t+1) s.td.nodeCount s.w).length ≤ 2*y :=
    (Stream.expansion_budget _ _ _ (false,false,false)).1
  have cube : n ≤ n^3 := (pow_one n).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have tests : (Frontier.scan [] g.pairs).gates ≤ 72*n^3 := scan_le g
  change r.total + (3*n + 2*(Frontier.scan [] g.pairs).gates +
    (Stream.program (s.t+1) s.td.nodeCount s.w).length + (16*y+3) + 2*y + cacheBits (s.t+1)) ≤ 22*z + 150*n^3
  omega

end Packet

theorem graph_solver (h : g.Exact G a) :
    let s := g.source
    ∃ r : Reading, ∃ z : Answer,
      (∀ tail, graph (g.bits ++ tail) = some (r,tail)) ∧
      (∀ tail, readReply (s.t+1) s.td.nodeCount s.w (r.reply ++ tail) = some (z,tail)) ∧
      z = (solve (Polynomial.X : Poly) (instructions a s.t s.td)).map exactValue ∧
      Histories s G a z ∧ r.total + g.extra ≤ g.budget := by
  intro s
  obtain ⟨r,z,run,read,eq,hist,_,_,_,_,total⟩ := uniform_solver h.valid
  exact ⟨r,z,fun tail => (graph_eq h tail).trans (run tail),read,eq,hist,
    Packet.budget_le total⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.spool_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.streamed_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.graph
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.graph_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.scan_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.budget_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.graph_solver

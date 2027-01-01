import URMPostorderRoll

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins

open URMTreewidth
variable {p t : ℕ}

def room (p t d : ℕ) := 2*((t+1)*(1+p)) + d * socketBits p t

/-- Old and new tables and the accumulated suffix of the socket
tape. The path is read-only. This counts payload, excluding control. -/
def payload (r u : Slots p t) (xs : Tape p t) : List Bool :=
  (codec p t).write r ++ (codec p t).write u ++ xs.flatMap (socketLayout p t).write

theorem payload_size (r u : Slots p t) (xs : Tape p t) :
    (payload r u xs).length = room p t xs.length := by
  have len : (xs.flatMap (socketLayout p t).write).length = xs.length * socketBits p t := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,Layout.fixed,ih,List.length_cons,Nat.succ_mul,
        Nat.add_comm]
  rw [payload,List.length_append,List.length_append,Codec.fixed,Codec.fixed,len,room,two_mul]

/-- Every recursive call prepends one record. Thus even including
the final leaf, every intermediate tape is a suffix of the result. -/
theorem suffix (td : NiceTD (BitVec p)) (lin : Frontier.noJoin td)
    (r : Slots p t) (xs : Tape p t) : xs <:+ roll td r xs := by
  induction td generalizing r xs with
  | leaf => exact ⟨[_],rfl⟩
  | join => contradiction
  | introV v c ih | forgetV v c ih | introE v w c ih =>
    rw [roll]
    exact (List.suffix_cons _ _).trans (ih lin _ _)

theorem peak {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}
    (h : td.RootValid G t) (lin : Frontier.noJoin td)
    (r u : Slots p t) {xs : Tape p t} (sub : xs <:+ roll td (blank p t) []) :
    (payload r u xs).length ≤ room p t td.nodeCount := by
  rw [start h lin] at sub
  have le := sub.length_le
  rw [sockets_length] at le
  rw [payload_size]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

def reserve (g : Packet) := room g.p (pathWidth g.pairs) (edgePath g.pairs).nodeCount

theorem reserve_le (g : Packet) : reserve g ≤ 188*g.bits.length^3 := by
  let n := g.bits.length
  let b := pathWidth g.pairs+1
  have sz : n = _ := g.size
  have pair : g.pairs.length = g.rows.length := List.length_map _
  have tw := path_width_le g.pairs
  have dw := path_nodes g.pairs
  have slots : b ≤ 2*n := by unfold b; omega
  have nodes : (edgePath g.pairs).nodeCount ≤ 6*n := by omega
  have sq : n ≤ n^2 := by rw [sq]; exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have cube : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have row := Nat.mul_le_mul slots (show 1+g.p ≤ 2*n by omega)
  rw [show 2*n*(2*n) = 4*n^2 by ring] at row
  have tags := Nat.mul_le_mul (show 4*b ≤ 8*n by omega) slots
  rw [show 8*n*(2*n) = 16*n^2 by ring] at tags
  have width : socketBits g.p (pathWidth g.pairs) ≤ 30*n^2 := by
    change 1+(3+2*b+4*b*b)+2*b+2*g.p ≤ _
    omega
  have tape := Nat.mul_le_mul nodes width
  rw [show 6*n*(30*n^2) = 180*n^3 by ring] at tape
  change 2*(b*(1+g.p)) + _ ≤ 188*n^3
  omega

def compile (s : Source) : Option Artifact := do
  let b := s.t+1
  let job := cached b
  let program ← spool b s.td.nodeCount s.w ((compactCodec b).write job.out)
  let tape := route s.rows (roll s.td (blank s.p s.t) [])
  some ⟨program ++ (commandCodec b s.w).series tape.bits,
    job.trials,s.td.nodeCount,tape.gates⟩

def driver (bits : List Bool) : Option (Reading × List Bool) := do
  let (g,tail) ← Packet.read bits
  let s := Frontier.prepare g
  let z ← compile s
  let (r,_) ← boot (s.t+1) s.td.nodeCount s.w z.program
  some (receipt (sourceBits s).length z r,tail)

variable {g : Packet} {G : SimpleGraph (BitVec g.p)} {a : Input (BitVec g.p)}

theorem compile_eq (h : g.Exact G a) : compile g.source = streamed g.source := by
  have lin : Frontier.noJoin g.source.td := path_linear g.pairs
  have eq : roll g.source.td (blank g.source.p g.source.t) [] = sockets g.source.t g.source.td :=
    start h.valid.valid lin
  simp only [compile,streamed,eq,plan_visits,sockets]

theorem driver_eq (h : g.Exact G a) (tail : List Bool) :
    driver (g.bits ++ tail) = graph (g.bits ++ tail) := by
  simp only [driver,graph,Packet.read_bits,Option.bind_eq_bind,Option.bind_some,
    Frontier.prepare_eq h,compile_eq h]

theorem driver_histogram (h : g.Exact G a) (req : (↑a.required : Set (Sym2 (BitVec g.p))) ⊆ G.edgeSet) :
    ∃ r : Reading, ∃ z : Answer,
      (∀ tail, driver (g.bits ++ tail) = some (r,tail)) ∧
      (∀ tail, readReply (pathWidth g.pairs+1) (edgePath g.pairs).nodeCount g.w
        (r.reply ++ tail) = some (z,tail)) ∧ Histogram G a z ∧
      r.total + g.extra + reserve g ≤
        22*coldBound (pathWidth g.pairs) (40*g.bits.length^2) + 338*g.bits.length^3 := by
  obtain ⟨r,z,run,read,hist,total⟩ := graph_histogram h req
  refine ⟨r,z,fun tail => (driver_eq h tail).trans (run tail),read,hist,?_⟩
  change r.total + g.extra ≤
    22*coldBound (pathWidth g.pairs) (40*g.bits.length^2) + 150*g.bits.length^3 at total
  have space := reserve_le g
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.payload_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.suffix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.reserve_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.compile_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.driver_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.driver_histogram

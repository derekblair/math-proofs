import URMPostorderAssemble

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth
variable {b d w : ℕ}

/-- The serialization and the physical evaluator use the same
fixed-width answer. A separate presence flag survives cancellation. -/
def answerCodec (b d w : ℕ) := (payloadCodec b d w).optional

structure Reading where
  reply : List Bool
  trials : ℕ
  visits : ℕ
  gates : ℕ
  traffic : ℕ
  peak : ℕ

/-- File accounting. Reserve the input and reply, three program images
(the produced fields, the serialized file and the loaded fields), all
routing gate outputs and the evaluator's local peak. This excludes
the workspace for enumerating predicates and constructing sockets. -/
def receipt (size : ℕ) (z : Artifact) (r : Result b d w) : Reading :=
  let reply := (answerCodec b d w).write r.answer
  ⟨reply,z.trials,z.visits,z.routing + r.gates,
    2*size + 4*z.program.length + 2*reply.length + r.traffic,
    size + 3*z.program.length + reply.length + z.routing + r.peak⟩

/-- One executable entry point. Dimension parsing and both boot and
reply use lists of bits. No bank, indices, schedule or masks are
external parameters. The suffix can contain another instance. -/
def cold (xs : List Bool) : Option (Reading × List Bool) :=
  (readSource xs).bind fun z =>
    let s := z.1
    let a := assemble s
    (boot (s.t+1) s.td.nodeCount s.w a.program).map fun y =>
      (receipt (xs.length - z.2.length) a y.1,z.2)

noncomputable def ideal (s : Source) (a : Input (BitVec s.p)) :=
  drive (library (directory (s.t+1)) s.td.nodeCount s.w) (locate (key (initial (s.t+1))))
    (commands s.w (instructions a s.t s.td)) []

variable {s : Source} {G : SimpleGraph (BitVec s.p)} {a : Input (BitVec s.p)}

theorem cold_eq (h : Admissible s G a) (tail : List Bool) :
    cold (sourceBits s ++ tail) =
      some (receipt (sourceBits s).length (assemble s) (ideal s a),tail) := by
  have start := assemble_boot h []
  simp only [List.append_nil] at start
  simp only [cold,readSource_bits,Option.bind_some,start,Option.map_some,
    List.length_append,Nat.add_sub_cancel,ideal]

theorem ideal_spec (h : Admissible s G a) :
    let b := s.t+1
    let d := s.td.nodeCount
    let w := s.w
    let u := instructions a s.t s.td
    let r := ideal s a
    r.answer.map observe = (solve (Polynomial.X : Poly) u).map exactValue ∧
    r.traffic = d * (2*cmdBits b w) + 4*d*Frame b d w ∧
    r.gates + r.traffic + (resident b d w + r.peak) ≤ envelope b d w := by
  intro b d w u r
  let e := directory b
  let k := locate (key (initial b))
  have hd : count u = d := schedule_nodes a s.td (fun _ => 0)
  obtain ⟨size,ans,g,tr,peak⟩ := tree_bound e u hd h.price
  have n : (commands w u).length = d := by
    rw [← commands_eq] at size
    simpa only [expandCode,List.length_map] using size
  have run := drive_eq (library e d w) k (commands w u) []
  rw [commands_eq,n] at run
  obtain ⟨answer,fee,traffic,space⟩ := run
  have gates := fee.le.trans (Nat.add_le_add_left g _)
  have time := traffic.trans (congrArg (d*(2*cmdBits b w) + ·) tr)
  have room := space.trans (Nat.add_le_add_right (Nat.add_le_add_right peak _) _)
  exact ⟨(congrArg (Option.map observe) answer).trans ans,time,
    le_trans (Nat.add_le_add (Nat.add_le_add gates time.le)
      (Nat.add_le_add_left room _)) (resources_le b d w)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.answerCodec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cold_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.ideal_spec

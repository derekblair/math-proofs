import URMPostorderSource
import URMPostorderFactoryBound

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth

/-- The compiled bit string and three distinct measures of its production.
The gate count begins at the edge records and fixed sockets. -/
structure Artifact where
  program : List Bool
  trials : ℕ
  visits : ℕ
  routing : ℕ

def assemble (s : Source) : Artifact :=
  let p := plan s.td (fun _ => (0 : Fin (s.t+1)))
  let cold := factory (s.t+1) s.td.nodeCount s.w
  let tape := route s.rows (p.emit [])
  ⟨writeProgram cold.out tape.bits,cold.trials,p.visits,tape.gates⟩

def routingFee (p b w m n : ℕ) := m * (12*kinds b) + m*n * routeFee p w

variable (s : Source)

/-- No appeal to correctness or even validity of the decomposition is
needed for the program length or the cold table bound. -/
theorem assemble_shape :
    (assemble s).program.length = resident (s.t+1) s.td.nodeCount s.w ∧
    (assemble s).trials ≤ factoryLimit (s.t+1) ∧
    (assemble s).visits = s.td.nodeCount := by
  have size (xs : List (Socket (BitVec s.p) (s.t+1))) :
      (route s.rows xs).bits.length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp only [route,pushCommand,List.length_cons,ih]
  exact ⟨program_length _ _ ((size _).trans (sockets_length s.t s.td)),factory_le _ _ _,
    plan_visits _ _⟩

structure Admissible (G : SimpleGraph (BitVec s.p)) (a : Input (BitVec s.p)) : Prop where
  valid : s.td.RootValid G s.t
  data : ∀ e ∈ s.td.introEdges, Supplied s.rows a e
  price : total Storage.price (instructions a s.t s.td) < 2^s.w

variable {s} {G : SimpleGraph (BitVec s.p)} {a : Input (BitVec s.p)}

/-- The stated score width suffices, including an edgeless graph. -/
theorem admissible_of_bound (valid : s.td.RootValid G s.t)
    (data : ∀ e ∈ s.td.introEdges, Supplied s.rows a e) (B : ℕ)
    (hw : ∀ e ∈ s.td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (width : objectiveBits s.td B ≤ s.w) : Admissible s G a :=
  ⟨valid,data,lt_of_lt_of_le (Storage.price_bound a valid.1 (fun _ => 0) B hw)
    (Nat.pow_le_pow_right (by decide) width)⟩

theorem routing_eq (h : Admissible s G a) :
    (assemble s).routing =
      routingFee s.p (s.t+1) s.w s.td.introEdges.card s.rows.length :=
  (route_spec s.rows a h.valid.1 h.data).2.2

private theorem program_eq (s : Source) :
    (assemble s).program = writeProgram (factory (s.t+1) s.td.nodeCount s.w).out
      (route s.rows (sockets s.t s.td)).bits := rfl

private theorem bridge {b d w : ℕ} (bits tail : List Bool) (L : Library b d w) (k : Address b)
    (xs : List (Command b w)) (z : Address b × Library b d w) (ys : List (Command b w))
    (hp : bits = writeProgram z ys) (hz : z = (k,L)) (hy : ys = xs) (len : ys.length = d) :
    boot b d w (bits ++ tail) = some (drive L k xs [],tail) := by
  subst bits z xs
  exact boot_write (k,L) ys len tail

/-- The machine starts with an empty operand stack and actually reads
the generated bits. The ideal bank and commands appear only on the
specification side. -/
theorem assemble_boot (h : Admissible s G a) (tail : List Bool) :
    boot (s.t+1) s.td.nodeCount s.w ((assemble s).program ++ tail) =
      some (drive (library (directory (s.t+1)) s.td.nodeCount s.w)
        (locate (key (initial (s.t+1)))) (commands s.w (instructions a s.t s.td)) [],tail) :=
  bridge _ _ _ _ _ _ _ (program_eq s) (factory_out _ _ _)
    (route_spec s.rows a h.valid.1 h.data).1 (route_spec s.rows a h.valid.1 h.data).2.1

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.assemble
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.assemble_shape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.admissible_of_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.routing_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.assemble_boot

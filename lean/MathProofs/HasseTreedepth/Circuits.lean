import MathProofs.HasseTreedepth.Parameterized

/-!
# The class W[1]

W[1] is defined through weighted satisfiability of Boolean circuits, as in Downey and Fellows,
*Fundamentals of Parameterized Complexity* (Springer, 2013), and Cygan, Fomin, Kowalik, Lokshtanov,
Marx, Pilipczuk, Pilipczuk and Saurabh, *Parameterized Algorithms* (Springer, 2015), Chapter 13: a
problem is in W[1] if it has an FPT reduction to Weighted Circuit Satisfiability for the circuits
of weft at most one and depth at most `d`, for some `d`. A gate is small if it reads at most two
nodes and large otherwise.

* A `Circuit` has `n` input nodes `0, …, n - 1` and a list of gates; gate `i` is node `n + i`.
  Every gate is an and, or or not gate with the list of the nodes it reads. The output is the last
  node.
* `WellFormed`: there is at least one gate, every gate reads only earlier nodes, a not gate reads
  exactly one node, and an and or or gate reads at least one, so that every path back from the
  output ends at an input.
* `depth` and `weft`: the largest number of gates, and of large gates (and and or gates that read
  more than two nodes), on a path from an input to the output.
* `wcs d`: given a circuit and `k`, is the circuit well formed, of weft at most one and depth at
  most `d`, and satisfied by an assignment with exactly `k` true inputs? The parameter is `k`.
  Codes that are not such circuits are no-instances.
* `W1 M P`: `P` has an FPT reduction in the cost model `M` to `wcs d` for some `d`.
* `W1Hard M Q`: every problem of `W1 M` has an FPT reduction in `M` to `Q`. It passes along FPT
  reductions (`W1Hard.trans`), and holds iff every `wcs d` reduces to `Q` (`w1Hard_iff`).

The FPT reductions of `Parameterized.lean` also bound the size of the image, which in a machine
model follows from the running time.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-! ### Circuits -/

/-- The kind of a gate. -/
inductive GateKind
  | and
  | or
  | not
  deriving DecidableEq

/-- A gate: its kind and the nodes it reads. -/
structure Gate where
  /-- The kind of the gate. -/
  kind : GateKind
  /-- The nodes the gate reads. -/
  ins : List ℕ

/-- **A Boolean circuit** with `n` inputs. Gate `i` is node `n + i`, and the last node is the
output. -/
structure Circuit where
  /-- The number of inputs. -/
  n : ℕ
  /-- The gates. -/
  gates : List Gate

/-- The number of a gate kind. -/
def GateKind.toNat : GateKind → ℕ
  | .and => 0
  | .or => 1
  | .not => 2

theorem GateKind.toNat_injective : Function.Injective GateKind.toNat := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

instance : Code GateKind := Code.via GateKind.toNat GateKind.toNat_injective

/-- The data of a gate. -/
def Gate.toData (g : Gate) : GateKind × List ℕ := (g.kind, g.ins)

theorem Gate.toData_injective : Function.Injective Gate.toData := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Gate.toData, Prod.mk.injEq] at h
  rw [h.1, h.2]

instance : Code Gate := Code.via Gate.toData Gate.toData_injective

/-- The data of a circuit. -/
def Circuit.toData (C : Circuit) : ℕ × List Gate := (C.n, C.gates)

theorem Circuit.toData_injective : Function.Injective Circuit.toData := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Circuit.toData, Prod.mk.injEq] at h
  rw [h.1, h.2]

instance : Code Circuit := Code.via Circuit.toData Circuit.toData_injective

/-- The value of a gate, given the values `v` of the earlier nodes. -/
def Gate.eval (g : Gate) (v : List Bool) : Bool :=
  match g.kind with
  | .and => g.ins.all fun j => v.getD j false
  | .or => g.ins.any fun j => v.getD j false
  | .not => !v.getD (g.ins.headD 0) false

/-- A large gate: an and or or gate that reads more than two nodes. -/
def Gate.large (g : Gate) : Bool := g.kind != .not && decide (2 < g.ins.length)

namespace Circuit

variable (C : Circuit)

/-- The values of all nodes, given the values `x` of the inputs. -/
def values (x : List Bool) : List Bool := C.gates.foldl (fun v g => v ++ [g.eval v]) x

/-- The output under the assignment `x`. -/
def output (x : Fin C.n → Bool) : Bool := (C.values (List.ofFn x)).getLastD false

/-- For every node, the largest total weight `w` of the gates on a path from an input to it. -/
def levels (w : Gate → ℕ) : List ℕ :=
  C.gates.foldl (fun l g => l ++ [w g + (g.ins.map fun j => l.getD j 0).foldr max 0])
    (List.replicate C.n 0)

/-- The largest number of gates on a path from an input to the output. -/
def depth : ℕ := (C.levels fun _ => 1).getLastD 0

/-- The largest number of large gates on a path from an input to the output. -/
def weft : ℕ := (C.levels fun g => if g.large then 1 else 0).getLastD 0

/-- There is a gate, every gate reads only earlier nodes, a not gate reads exactly one node, and
an and or or gate reads at least one. -/
def WellFormed : Prop :=
  0 < C.gates.length ∧ ∀ i (h : i < C.gates.length), (∀ j ∈ C.gates[i].ins, j < C.n + i) ∧
    0 < C.gates[i].ins.length ∧ (C.gates[i].kind = .not → C.gates[i].ins.length = 1)

instance : Decidable C.WellFormed := by unfold WellFormed; infer_instance

end Circuit

/-! ### Weighted circuit satisfiability and W[1] -/

/-- **Weighted Circuit Satisfiability** for the circuits of weft at most one and depth at most
`d`, with parameter `k`. -/
def wcs (d : ℕ) : ParamProblem where
  I := Circuit × ℕ
  size q := csize q
  param q := q.2
  Yes q := q.1.WellFormed ∧ q.1.weft ≤ 1 ∧ q.1.depth ≤ d ∧
    ∃ x : Fin q.1.n → Bool, (univ.filter fun i => x i = true).card = q.2 ∧ q.1.output x = true

/-- **W[1]**: the problems with an FPT reduction in `M` to weighted satisfiability of the
circuits of weft at most one and depth at most `d`, for some `d`. -/
def W1 (M : CostModel) (P : ParamProblem) : Prop := ∃ d, Nonempty (FPTReduction M P (wcs d))

/-- **W[1]-hardness** in `M`: every problem of W[1] has an FPT reduction to `Q`. -/
def W1Hard (M : CostModel) (Q : ParamProblem) : Prop :=
  ∀ P, W1 M P → Nonempty (FPTReduction M P Q)

/-- The circuit problems are in W[1]. -/
theorem w1_wcs (M : CostModel) (d : ℕ) : W1 M (wcs d) := ⟨d, ⟨FPTReduction.refl M (wcs d)⟩⟩

variable {M : CostModel}

/-- W[1]-hardness passes along FPT reductions. -/
theorem W1Hard.trans {Q R : ParamProblem} (h : W1Hard M Q) (G : FPTReduction M Q R) :
    W1Hard M R := fun P hP =>
  let ⟨F⟩ := h P hP
  ⟨F.trans G⟩

/-- A problem is W[1]-hard iff every circuit problem `wcs d` has an FPT reduction to it. -/
theorem w1Hard_iff {Q : ParamProblem} :
    W1Hard M Q ↔ ∀ d, Nonempty (FPTReduction M (wcs d) Q) :=
  ⟨fun h d => h _ (w1_wcs M d), fun h _ ⟨d, ⟨F⟩⟩ =>
    let ⟨G⟩ := h d
    ⟨F.trans G⟩⟩

end Param

end HasseTreedepth

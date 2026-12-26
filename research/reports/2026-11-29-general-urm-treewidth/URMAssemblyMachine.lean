import URMAssemblyTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
open URMTreewidth

/-- Compilation is independent of all ports. Record the number of
comparisons during collection, excluding the final root lookup. -/
structure Product (V : Type) (n m : ℕ) where
  machine : Machine V n m
  tests : ℕ

variable {V : Type} [LinearOrder V]

def prepare (t n : ℕ) (td : NiceTD V) : Product V n td.introEdges.card :=
  let a := build td (fun _ => (0 : Fin (t+1))) (Book.start (n := n) (m := td.introEdges.card))
  let x := rootRef (key (initial (t+1))) a.rows
  ⟨⟨a.book.length,a.book.code,link n a.book.length x⟩,a.tests⟩

variable [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem prepare_spec (t n : ℕ) (td : NiceTD V) :
    let m := td.introEdges.card
    let a := prepare t n td
    a.machine.length ≤ td.nodeCount * writes (t+1) ∧
    a.tests ≤ td.nodeCount * (attempts (t+1) * states (t+1)) ∧
    ∀ p : Ports V n, (a.machine.eval p).result.value = run p (output t td) := by
  intro m a
  let f := fun _ : V => (0 : Fin (t+1))
  let s : Book V n m := Book.start
  have h := build_spec td f s
  have hit := rootRef_spec (key (initial (t+1))) h.rows
  refine ⟨?_,h.count.le.trans (scheduled_collection (base m : Word m) (unrestricted V) t td),?_⟩
  · have size := h.size
    change (build td f s).book.length ≤ 0 + _ at size
    rw [zero_add] at size
    exact size
  intro p
  exact (answer_spec p a.machine.code a.machine.pin).1.trans (hit.2 p)

/-- This is a statement about the returned code for every supplied
decomposition. The traversal does not use the existential DAG bound. -/
theorem prepare_value (h : td.SubtreeValid G t) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    let n := Nat.log 2 td.introEdges.card + 1 + B
    readCell ((prepare t n td).machine.eval (ports a n)).result.value = packed a t td := by
  intro n
  exact (congrArg readCell ((prepare_spec t n td).2.2 (ports a n))).trans
    (network_result a h B hw)

theorem writes_power (b : ℕ) : writes b ≤ 3 * 2^attemptBits b := by
  rw [writes,mul_comm]
  exact Nat.mul_le_mul_left _ (attempts_power b)

theorem writes_le (b n m : ℕ) : writes b ≤ perNode b n m := by
  rw [writes,perNode]
  refine Nat.mul_le_mul (attempts_power b) ?_
  unfold priceP priceA
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.prepare_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.prepare_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.writes_power
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.writes_le

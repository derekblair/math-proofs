import URMKeyBitsGather

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
open Routing URMChoice Assembly URMTreewidth
variable {b : ℕ} {V : Type} [LinearOrder V] [Fintype V]

def nodeGates (m : ℕ) (t : Tree b) :=
  collectGates (incoming (compile (base m : Word m) t))

theorem total_gates (m : ℕ) (t : Tree b) :
    total (nodeGates m) t ≤ total (collectionTests (base m : Word m)) t * gateLimit b := by
  have le (u : Tree b) : nodeGates m u ≤ collectionTests (base m : Word m) u * gateLimit b :=
    collect_bound _ (incoming_good (base m : Word m) u)
  induction t with
  | empty => exact le .empty
  | add x t ih =>
    simp only [total,add_mul]
    exact Nat.add_le_add ih (le _)
  | drop x t ih =>
    simp only [total,add_mul]
    exact Nat.add_le_add ih (le _)
  | edge x y req allow w t ih =>
    simp only [total,add_mul]
    exact Nat.add_le_add ih (le _)
  | join l r hl hr =>
    simp only [total,add_mul]
    exact Nat.add_le_add (Nat.add_le_add hl hr) (le _)

def rootGates (t n : ℕ) (td : NiceTD V) :=
  let a := build td (fun _ => (0 : Fin (t+1))) (Book.start (n := n) (m := td.introEdges.card))
  (lookupRoot (key (initial (t+1))) a.rows).gates

theorem root_bound (t n : ℕ) (td : NiceTD V) :
    rootGates t n td ≤ states (t+1) * gateLimit (t+1) := by
  let m := td.introEdges.card
  let f := fun _ : V => (0 : Fin (t+1))
  let s : Book V n m := Book.start
  let a := build td f s
  let rs := table (reference m td f)
  let k := key (initial (t+1))
  have keys : a.rows.map Prod.fst = rs.map Prod.fst :=
    (paired_keys (build_spec td f s).rows).trans (network_aligned m td f)
  have len : rs.length ≤ states (t+1) :=
    table_length (base m : Word m) (schedule (unrestricted V) td f)
  change (lookupRoot k a.rows).gates ≤ _
  rw [lookupRoot_spec]
  change scanGates k (a.rows.map Prod.fst) ≤ _
  rw [keys]
  exact (scan_bound k (initial_good _) rs).trans
    (Nat.mul_le_mul_right _ ((probes_le k rs).trans len))

def keyGates (t n : ℕ) (td : NiceTD V) :=
  total (nodeGates td.introEdges.card) (instructions (unrestricted V) t td) +
    rootGates t n td

/-- The extra table scan is the single lookup of the initial key. -/
theorem keyGates_bound (t n : ℕ) (td : NiceTD V) :
    keyGates t n td ≤ ((prepare t n td).tests + states (t+1)) * gateLimit (t+1) := by
  let m := td.introEdges.card
  let f := fun _ : V => (0 : Fin (t+1))
  let s : Book V n m := Book.start
  have eq : (prepare t n td).tests = allTests m td f := (build_spec td f s).count
  rw [eq,add_mul]
  exact Nat.add_le_add (total_gates m (instructions (unrestricted V) t td)) (root_bound t n td)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.total_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.root_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.keyGates_bound

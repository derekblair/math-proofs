import URMLinkScript

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open Assembly KeyBits KeyBits.Canon URMTreewidth

variable {V : Type} [LinearOrder V] [Fintype V] {t b w h n m : ℕ}

def localCost (m : ℕ) (tree : Tree b) := nodeCost m tree + nodeGates m tree

theorem total_split (m : ℕ) (tree : Tree b) :
    total (localCost m) tree = total (nodeCost m) tree + total (nodeGates m) tree := by
  induction tree <;> simp_all only [total,localCost] <;> omega

theorem last_node (p : BitField (Sym2 V) w) (td : NiceTD V)
    (f : V → Fin (t+1)) (s : Book V n m) (fit : (build td f s).book.length < 2^h) :
    let a := frame td f s
    let tree := schedule (unrestricted V) td f
    node (snapshot h p a.book) (rawInput m tree) (a.ops.map (taskOf h n p)) =
      ⟨pack h p (storedBatch (build td f s)),localCost m tree⟩ := by
  have room : (stepBits (frame td f s) (schedule (unrestricted V) td f)).value.book.length <
      2^h := by
    rw [frame_spec]
    exact fit
  have eq := node_spec p (frame td f s) (schedule (unrestricted V) td f) room
  rw [frame_spec] at eq
  exact eq

theorem strip_book (s : Book V n m) (k : ℕ) (xs : Jobs (State (t+1)) V m) :
    (strip s k xs).book = s := rfl

theorem strip_tasks (h : ℕ) (p : BitField (Sym2 V) w) (s : Book V n m)
    (k : ℕ) (xs : Jobs (State (t+1)) V m) :
    (strip s k xs).ops.map (taskOf h n p) = tasks h n p xs := by
  simp only [strip,tasks,List.map_map,Function.comp_def]

/-- Simultaneous agreement on all emitted records, the next clock,
the accumulated link cost, the ordered table and both key charges.
The node budget is enough even for the second subtree of a join. -/
theorem assemble_spec (p : BitField (Sym2 V) w) (td : NiceTD V)
    (f : V → Fin (t+1)) (s : Book V n m)
    (room : s.length + td.nodeCount * writes (t+1) < 2^h) :
    assemble (script p n m td f) (snapshot h p s) =
      ⟨pack h p (storedBatch (build td f s)),
        total (localCost m) (schedule (unrestricted V) td f)⟩ := by
  induction td generalizing f s with
  | leaf =>
    have last := last_node p .leaf f s ((build_spec .leaf f s).size.trans_lt room)
    simp only [frame,strip_book,strip_tasks] at last
    rw [script,assemble,fixed_tasks h n p]
    exact last
  | introV v c ih =>
    have last := last_node p (.introV v c) f s ((build_spec (.introV v c) f s).size.trans_lt room)
    simp only [frame,strip_book,strip_tasks] at last
    rw [NiceTD.nodeCount,add_mul,one_mul] at room
    have prev := ih f s (by omega)
    have ops := unary_spec h p c f s (fun u => fixedSeeds w n (introduce (f v) u))
      (fun u => constants (introduce (f v) u)) (fun u => fixed_tasks h n p (introduce (f v) u))
    simp only [script,assemble,prev,pack,storedBatch,ops]
    rw [last]
    <;> rfl
  | forgetV v c ih =>
    have last := last_node p (.forgetV v c) f s ((build_spec (.forgetV v c) f s).size.trans_lt room)
    simp only [frame,strip_book,strip_tasks] at last
    rw [NiceTD.nodeCount,add_mul,one_mul] at room
    let g := Program.restore (c.bag.erase v) f v
    have prev := ih g s (by omega)
    have ops := unary_spec h p c g s (fun u => fixedSeeds w n (forget (g v) u))
      (fun u => constants (forget (g v) u)) (fun u => fixed_tasks h n p (forget (g v) u))
    dsimp only [g] at prev ops
    simp only [script,assemble,prev,pack,storedBatch,ops]
    rw [last]
    <;> rfl
  | introE u v c ih =>
    have last := last_node p (.introE u v c) f s
      ((build_spec (.introE u v c) f s).size.trans_lt room)
    simp only [frame,strip_book,strip_tasks] at last
    rw [NiceTD.nodeCount,add_mul,one_mul] at room
    have prev := ih f s (by omega)
    have ops := unary_spec h p c f s (edgeSeeds n m (p.bits s(u,v)) (f u) (f v))
      (edgeJobs m s(u,v) (f u) (f v)) (edge_tasks h n m p s(u,v) (f u) (f v))
    simp only [script,assemble,prev,pack,storedBatch,ops]
    rw [last]
    <;> rfl
  | join l r il ir =>
    have last := last_node p (.join l r) f s ((build_spec (.join l r) f s).size.trans_lt room)
    simp only [frame,strip_book,strip_tasks] at last
    rw [NiceTD.nodeCount,add_mul,one_mul,add_mul] at room
    have left := il f s (by omega)
    have len := (build_spec l f s).size
    have right := ir f (build l f s).book (by omega)
    have ops := binary_spec h p l r f s (build l f s).book
    simp only [script,assemble,left,right,pack,storedBatch,ops]
    rw [last]
    <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.total_split
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.last_node
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.strip_book
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.strip_tasks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.assemble_spec

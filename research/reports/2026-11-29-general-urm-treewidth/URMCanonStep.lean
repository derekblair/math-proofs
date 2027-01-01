import URMCanonTotal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
open Assembly URMChoice URMTreewidth
variable {V : Type} [LinearOrder V] {t n m : ℕ}

/-- The book and comparison count after the children, followed by
operations in emission order. No target keys are part of this input. -/
structure Frame (V : Type) (n m : ℕ) where
  book : Book V n m
  earlier : ℕ
  ops : List (Job V m)

def stepBits (a : Frame V n m) (tree : Tree (t+1)) : Output (Batch (List Bool) V n m) :=
  let r := runNode a.book tree a.ops
  ⟨⟨r.value.book,r.value.rows,a.earlier+r.value.tests⟩,r.gates⟩

def strip (s : Book V n m) (k : ℕ) (xs : Jobs (State (t+1)) V m) : Frame V n m :=
  ⟨s,k,xs.map Prod.snd⟩

theorem stepBits_spec (s : Book V n m) (k : ℕ) (tree : Tree (t+1))
    {xs : Jobs (State (t+1)) V m} {ys : Blocks (State (t+1)) V m}
    (jobs : Pairs (Ready s 2) xs ys)
    (shape : Aligned ys (incoming (compile (base m : Word m) tree))) :
    stepBits (strip s k xs) tree =
      ⟨storedBatch (finishNode s k xs),nodeCost m tree + nodeGates m tree⟩ := by
  simp only [stepBits,strip,runNode_spec s tree jobs shape,nodeCost,incoming_gates,nodeGates]
  <;> rfl

/-- Expose the last batch of the existing postorder compiler. This
is the reference producer of operations, outside the key gate count. -/
def frame : NiceTD V → (V → Fin (t+1)) → Book V n m → Frame V n m
  | .leaf, _, s => strip s 0 (constants [(key (initial (t+1)),0,1)])
  | .introV v c, f, s =>
    let a := build c f s
    strip a.book a.tests (spread a.rows fun u => constants (introduce (f v) u))
  | .forgetV v c, f, s =>
    let g := Program.restore (c.bag.erase v) f v
    let a := build c g s
    strip a.book a.tests (spread a.rows fun u => constants (forget (g v) u))
  | .introE u v c, f, s =>
    let a := build c f s
    strip a.book a.tests (spread a.rows (edgeJobs m s(u,v) (f u) (f v)))
  | .join l r, f, s =>
    let a := build l f s
    let d := build r f a.book
    strip d.book (a.tests+d.tests)
      (spread a.rows fun u => spread d.rows fun v => constants (Program.join u v))

/-- For every node of every supplied tree the actual operations meet
the alignment hypothesis. The gates here are local to the node. -/
theorem frame_spec [Fintype V] (td : NiceTD V) (f : V → Fin (t+1)) (s : Book V n m) :
    let tree := schedule (unrestricted V) td f
    stepBits (frame td f s) tree =
      ⟨storedBatch (build td f s),nodeCost m tree + nodeGates m tree⟩ := by
  cases td with
  | leaf =>
    have shape : Aligned (V := V) (m := m) (literals [(key (initial (t+1)),0,1)])
        (incoming (reference m .leaf f)) := aligned_literals [(key (initial (t+1)),0,1)]
    exact stepBits_spec s 0 (schedule (unrestricted V) .leaf f)
      (constants_spec s 2 [(key (initial (t+1)),0,1)]) shape
  | introV v c =>
    have a := build_spec c f s
    exact stepBits_spec (build c f s).book (build c f s).tests
      (schedule (unrestricted V) (.introV v c) f)
      (spread_spec (c := 1) a.rows (fun u => constants_spec _ 1 (introduce (f v) u)))
      (align_intro m v c f (network_aligned m c f))
  | forgetV v c =>
    let g := Program.restore (c.bag.erase v) f v
    have a := build_spec c g s
    exact stepBits_spec (build c g s).book (build c g s).tests
      (schedule (unrestricted V) (.forgetV v c) f)
      (spread_spec (c := 1) a.rows (fun u => constants_spec _ 1 (forget (g v) u)))
      (align_forget m v c f (network_aligned m c))
  | introE u v c =>
    have a := build_spec c f s
    exact stepBits_spec (build c f s).book (build c f s).tests
      (schedule (unrestricted V) (.introE u v c) f)
      (spread_spec (c := 1) a.rows (edge_spec _ s(u,v) (f u) (f v)))
      (align_insert m u v c f (network_aligned m c f))
  | join l r =>
    let left := build l f s
    let right := build r f left.book
    have a := build_spec l f s
    have d := build_spec r f left.book
    exact stepBits_spec right.book (left.tests+right.tests) (schedule (unrestricted V) (.join l r) f)
      (spread_spec (c := 1) (keep_table d.kept a.rows) fun u =>
        spread_spec (c := 0) d.rows fun v => constants_spec _ 0 (Program.join u v))
      (align_join m l r f (network_aligned m l f) (network_aligned m r f))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.stepBits_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.frame_spec

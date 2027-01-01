import URMAssemblyCollect

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
open URMTreewidth URMChoice
variable {V : Type} [LinearOrder V] {t n m : ℕ}

/-- One postorder traversal, threading a single instruction prefix.
The left table at a join stays available throughout the right subtree.
No Term, masks, objective weights or circuit existence proofs are inputs. -/
def build : NiceTD V → (V → Fin (t+1)) → Book V n m → Batch (State (t+1)) V n m
  | .leaf, _, s => finishNode s 0 (constants [(key (initial (t+1)),0,1)])
  | .introV v c, f, s =>
    let a := build c f s
    finishNode a.book a.tests (spread a.rows fun u => constants (introduce (f v) u))
  | .forgetV v c, f, s =>
    let g := Program.restore (c.bag.erase v) f v
    let a := build c g s
    finishNode a.book a.tests (spread a.rows fun u => constants (forget (g v) u))
  | .introE u v c, f, s =>
    let a := build c f s
    finishNode a.book a.tests (spread a.rows (edgeJobs m s(u,v) (f u) (f v)))
  | .join l r, f, s =>
    let a := build l f s
    let d := build r f a.book
    finishNode d.book (a.tests+d.tests)
      (spread a.rows fun u => spread d.rows fun v => constants (Program.join u v))

def writes (b : ℕ) := attempts b * 3

structure Done {K : Type} (s : Book V n m) (budget tests : ℕ)
    (a : Batch K V n m) (ys : Blocks K V m) : Prop where
  kept : Keeps s a.book
  size : a.book.length ≤ s.length + budget
  rows : Pairs (Holds a.book) a.rows ys
  count : a.tests = tests

variable [Fintype V]

def nodeTests (m : ℕ) (td : NiceTD V) (f : V → Fin (t+1)) :=
  collectionTests (base m : Word m) (schedule (unrestricted V) td f)

def allTests (m : ℕ) (td : NiceTD V) (f : V → Fin (t+1)) :=
  total (collectionTests (base m : Word m)) (schedule (unrestricted V) td f)

theorem finish_spec {s u : Book V n m} {budget before tests : ℕ}
    {xs : Jobs (State (t+1)) V m} {ys : Blocks (State (t+1)) V m}
    {td : NiceTD V} {f : V → Fin (t+1)}
    (keep : Keeps s u) (len : u.length ≤ s.length + budget) (eq : before = tests)
    (jobs : Pairs (Ready u 2) xs ys)
    (shape : Aligned ys (incoming (reference m td f))) :
    Done s (budget + writes (t+1)) (tests + nodeTests m td f)
      (finishNode u before xs) (groupRows ys) := by
  obtain ⟨more,cost,rows,count⟩ := gather_spec jobs shape
  refine ⟨keep.trans more,?_,rows,congrArg₂ Nat.add eq count⟩
  rw [← Nat.add_assoc]
  exact cost.trans (Nat.add_le_add len (Nat.mul_le_mul_right 3 (raw_length shape)))

/-- Both exact key probe counts and every reference in the result table
are related to the previous ordered network, before running any query. -/
theorem build_spec (td : NiceTD V) (f : V → Fin (t+1)) (s : Book V n m) :
    Done s (td.nodeCount * writes (t+1)) (allTests m td f)
      (build td f s) (network m td f) := by
  induction td generalizing f s with
  | leaf =>
    have shape : Aligned (V := V) (m := m) (literals [(key (initial (t+1)),0,1)])
        (incoming (reference m .leaf f)) := aligned_literals [(key (initial (t+1)),0,1)]
    have h := finish_spec (budget := 0) (Keeps.refl s) le_rfl (rfl : 0 = 0)
      (constants_spec s 2 [(key (initial (t+1)),0,1)]) shape
    rw [build,network,NiceTD.nodeCount,one_mul]
    rw [zero_add,zero_add] at h
    exact h
  | introV v c ih =>
    have a := ih f s
    rw [build,network,NiceTD.nodeCount,add_mul,one_mul]
    exact finish_spec a.kept a.size a.count
      (spread_spec (c := 1) a.rows (fun u => constants_spec _ 1 (introduce (f v) u)))
      (align_intro m v c f (network_aligned m c f))
  | forgetV v c ih =>
    let g := Program.restore (c.bag.erase v) f v
    have a := ih g s
    rw [build,network,NiceTD.nodeCount,add_mul,one_mul]
    exact finish_spec a.kept a.size a.count
      (spread_spec (c := 1) a.rows (fun u => constants_spec _ 1 (forget (g v) u)))
      (align_forget m v c f (network_aligned m c))
  | introE u v c ih =>
    have a := ih f s
    rw [build,network,NiceTD.nodeCount,add_mul,one_mul]
    exact finish_spec a.kept a.size a.count
      (spread_spec (c := 1) a.rows (edge_spec _ s(u,v) (f u) (f v)))
      (align_insert m u v c f (network_aligned m c f))
  | join l r il ir =>
    have a := il f s
    have d := ir f (build l f s).book
    have len : (build r f (build l f s).book).book.length ≤
        s.length + (l.nodeCount * writes (t+1) + r.nodeCount * writes (t+1)) := by
      rw [← Nat.add_assoc]
      exact d.size.trans (Nat.add_le_add_right a.size _)
    rw [build,network,NiceTD.nodeCount,add_mul,one_mul,add_mul]
    exact finish_spec (a.kept.trans d.kept) len (congrArg₂ Nat.add a.count d.count)
      (spread_spec (c := 1) (keep_table d.kept a.rows) fun u =>
        spread_spec (c := 0) d.rows fun v => constants_spec _ 0 (Program.join u v))
      (align_join m l r f (network_aligned m l f) (network_aligned m r f))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.finish_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.build_spec

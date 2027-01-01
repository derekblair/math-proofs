import URMPostorderAdvice

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth
variable {V : Type} {b t : ℕ}

/-- An edge socket keeps its input address and two bag slots. The
decomposition fixes all other commands, including join direction. -/
inductive Socket (V : Type) (b : ℕ) where
  | fixed (k : Kind b)
  | edge (x y : Fin b) (e : Sym2 V)

structure Plan (V : Type) (b : ℕ) where
  rank : ℕ
  visits : ℕ
  emit : List (Socket V b) → List (Socket V b)

def references : List (Socket V b) → List (Sym2 V)
  | [] => []
  | .fixed _ :: xs => references xs
  | .edge _ _ e :: xs => e :: references xs

theorem references_le (xs : List (Socket V b)) : (references xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => cases x <;> simp only [references,List.length_cons] <;> omega

variable [DecidableEq V]

/-- Compute the ranks once, passing slot assignments downwards and
assembling emitters upwards. Each emitter prepends its result to a
supplied tail. The visit count counts recursive plan nodes only.
Bag extraction, slot assignment and input addressing need separate
costs in a bit model. -/
def plan : NiceTD V → (V → Fin (t+1)) → Plan V (t+1)
  | .leaf, _ => ⟨0,1,fun z => .fixed (.inl 0) :: z⟩
  | .introV v c, f =>
    let p := plan c f
    ⟨p.rank,p.visits+1,fun z => p.emit (.fixed (.inr (.inl (f v))) :: z)⟩
  | .forgetV v c, f =>
    let g := restore (c.bag.erase v) f v
    let p := plan c g
    ⟨p.rank,p.visits+1,fun z => p.emit (.fixed (.inr (.inr (.inl (g v)))) :: z)⟩
  | .introE u v c, f =>
    let p := plan c f
    ⟨p.rank,p.visits+1,fun z => p.emit (.edge (f u) (f v) s(u,v) :: z)⟩
  | .join l r, f =>
    let p := plan l f
    let q := plan r f
    ⟨if p.rank = q.rank then p.rank + 1 else max p.rank q.rank,
      p.visits + q.visits + 1,fun z =>
        if q.rank ≤ p.rank then
          p.emit (q.emit (.fixed (.inr (.inr (.inr (.inr false)))) :: z))
        else q.emit (p.emit (.fixed (.inr (.inr (.inr (.inr true)))) :: z))⟩

def sockets (t : ℕ) (td : NiceTD V) := (plan td (fun _ => (0 : Fin (t+1)))).emit []

theorem plan_visits (td : NiceTD V) (f : V → Fin (t+1)) :
    (plan td f).visits = td.nodeCount := by
  induction td generalizing f <;> simp only [plan,NiceTD.nodeCount, *]

theorem plan_length (td : NiceTD V) (f : V → Fin (t+1)) (z : List (Socket V (t+1))) :
    ((plan td f).emit z).length = td.nodeCount + z.length := by
  induction td generalizing f z with
  | leaf => simp only [plan,List.length_cons,NiceTD.nodeCount]; omega
  | introV v c ih | forgetV v c ih | introE u v c ih =>
    simp only [plan,ih,List.length_cons,NiceTD.nodeCount]; omega
  | join l r hl hr =>
    simp only [plan,NiceTD.nodeCount]
    split <;> simp only [hl,hr,List.length_cons] <;> omega

theorem sockets_length (t : ℕ) (td : NiceTD V) :
    (sockets t td).length = td.nodeCount := by
  simp only [sockets,plan_length,List.length_nil,add_zero]

theorem plan_rank (a : Input V) (td : NiceTD V) (f : V → Fin (t+1)) :
    (plan td f).rank = level (schedule a td f) := by
  induction td generalizing f <;> simp only [plan,schedule,level, *]

/-- Specification for plugging one input into a socket. -/
def attached (a : Input V) (w : ℕ) : Socket V b → Command b w
  | .fixed k => cmd w k
  | .edge x y e => cmd w (.inr (.inr (.inr (.inl
      (x,y,decide (e ∈ a.required),decide (e ∈ a.allowed)))))) (some (a.weight e))

theorem plan_emit (a : Input V) (w : ℕ) (td : NiceTD V) (f : V → Fin (t+1))
    (z : List (Socket V (t+1))) :
    ((plan td f).emit z).map (attached a w) =
      commands w (schedule a td f) ++ z.map (attached a w) := by
  induction td generalizing f z with
  | leaf => rfl
  | introV v c ih | forgetV v c ih | introE u v c ih =>
    simp only [plan,schedule,commands,ih,List.map_cons,attached,List.append_assoc,
      List.singleton_append]
  | join l r hl hr =>
    simp only [plan,schedule,commands,plan_rank a]
    split <;> simp only [hl,hr,List.map_cons,attached,List.append_assoc,List.singleton_append]

theorem plan_references (td : NiceTD V) (f : V → Fin (t+1)) (z : List (Socket V (t+1)))
    (i : Sym2 V) :
    i ∈ references ((plan td f).emit z) ↔ i ∈ td.introEdges ∨ i ∈ references z := by
  induction td generalizing f z with
  | leaf => simp [plan,references,NiceTD.introEdges]
  | introV v c ih | forgetV v c ih =>
    simp only [plan,ih,references,NiceTD.introEdges]
  | introE u v c ih =>
    simp only [plan,ih,references,List.mem_cons,NiceTD.introEdges,Finset.mem_insert]
    tauto
  | join l r hl hr =>
    simp only [plan,NiceTD.introEdges,Finset.mem_union]
    split <;> simp only [hl,hr,references] <;> tauto

theorem plan_edge_count (a : Input V) (td : NiceTD V) (f : V → Fin (t+1))
    (z : List (Socket V (t+1))) :
    (references ((plan td f).emit z)).length =
      total (edgeCost (fun _ _ _ => 1)) (schedule a td f) + (references z).length := by
  induction td generalizing f z with
  | leaf => simp [plan,schedule,total,edgeCost,references]
  | introV v c ih | forgetV v c ih | introE u v c ih =>
    simp only [plan,schedule,total,edgeCost,ih,references,List.length_cons]; omega
  | join l r hl hr =>
    simp only [plan,schedule,total,edgeCost]
    split <;> simp only [hl,hr,references] <;> omega

/-- The edge payloads may be supplied in this order. Each introduced
edge occurs exactly once, even when the right child runs first. -/
theorem references_exact {G : SimpleGraph V} {td : NiceTD V} (a : Input V)
    (h : td.SubtreeValid G t) :
    let es := references (sockets t td)
    es.toFinset = td.introEdges ∧ es.length = td.introEdges.card ∧ es.Nodup := by
  intro es
  have dom : es.toFinset = td.introEdges := by
    ext i
    simp only [es,sockets,List.mem_toFinset,plan_references,references,List.not_mem_nil,or_false]
  have size : es.length = td.introEdges.card := by
    unfold es sockets
    rw [plan_edge_count a,schedule_edges a _ h]
    simp [references]
  refine ⟨dom,size,?_⟩
  rw [List.nodup_iff_length_dedup_eq,← List.card_toFinset,dom,size]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.references_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.plan_visits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.plan_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.sockets_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.plan_rank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.plan_emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.plan_references
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.plan_edge_count
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.references_exact

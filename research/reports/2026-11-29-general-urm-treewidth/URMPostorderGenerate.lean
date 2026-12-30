import URMPostorderUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth
variable {p t : ℕ}

/-- Sort the two endpoint words so the encoder can start with
unordered graph edges. -/
def orderedEnds (x y : BitVec p) :=
  if x.toNat ≤ y.toNat then (x,y) else (y,x)

theorem orderedEnds_comm (x y : BitVec p) : orderedEnds x y = orderedEnds y x := by
  unfold orderedEnds
  split <;> split
  · have eq : x = y := BitVec.toNat_injective (by omega)
    rw [eq]
  · rfl
  · rfl
  · omega

def endpointsOf : Sym2 (BitVec p) → BitVec p × BitVec p :=
  Sym2.lift ⟨orderedEnds,orderedEnds_comm⟩

theorem endpointsOf_eq (e : Sym2 (BitVec p)) : s((endpointsOf e).1,(endpointsOf e).2) = e := by
  induction e using Sym2.ind with
  | _ x y =>
    change s((orderedEnds x y).1,(orderedEnds x y).2) = s(x,y)
    unfold orderedEnds
    split
    · rfl
    · exact Sym2.eq_swap

def graphRows (w : ℕ) (a : Input (BitVec p)) (es : List (Sym2 (BitVec p))) :=
  es.map fun e => (endpointsOf e,edgeInputs w a e)

theorem supplied_graphRows (w : ℕ) (a : Input (BitVec p)) (es : List (Sym2 (BitVec p)))
    (e : Sym2 (BitVec p)) (he : e ∈ es) : Supplied (graphRows w a es) a e := by
  refine ⟨⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,endpointsOf_eq e⟩,?_⟩
  intro r hr h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact congrArg (edgeInputs w a) ((endpointsOf_eq i).symm.trans h)

/-- A canonical source for every supplied valid tree. The table of
records has one row per graph edge. It does not enumerate nonedges. -/
def generate (t B : ℕ) (td : NiceTD (BitVec p)) (a : Input (BitVec p)) : Source :=
  let w := objectiveBits td B
  ⟨p,t,w,td,graphRows w a (references (sockets t td))⟩

variable {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}
    (B : ℕ) (a : Input (BitVec p)) (valid : td.RootValid G t)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)

include valid hw in
theorem generate_spec :
    Admissible (generate t B td a) G a ∧
    (generate t B td a).rows.length = td.introEdges.card ∧
    (sourceBits (generate t B td a)).length ≤
      sourceLimit p t td.nodeCount (objectiveBits td B) td.introEdges.card := by
  obtain ⟨dom,size,_⟩ := references_exact a valid.1
  have len : (generate t B td a).rows.length = td.introEdges.card := by
    simp only [generate,graphRows,List.length_map,size]
  refine ⟨admissible_of_bound valid ?_ B hw le_rfl,len,?_⟩
  · intro e he
    apply supplied_graphRows
    exact List.mem_toFinset.mp (dom.symm ▸ he)
  · have bound := source_le (generate t B td a)
    rw [len] at bound
    exact bound

include valid hw in
/-- Only validity and the edge weight promise remain as premises.
The bound is polynomial in the displayed source length allowance at
fixed width. It concerns the five counters of Reading. -/
theorem generated_solver :
    let w := objectiveBits td B
    let s := generate t B td a
    ∃ r : Reading, ∃ z : Answer,
      (∀ tail, cold (sourceBits s ++ tail) = some (r,tail)) ∧
      (∀ tail, readReply (t+1) td.nodeCount w (r.reply ++ tail) = some (z,tail)) ∧
      z = (solve (Polynomial.X : Poly) (instructions a t td)).map exactValue ∧
      Histories s G a z ∧
      r.total ≤ coldBound t (sourceLimit p t td.nodeCount w td.introEdges.card) := by
  intro w s
  obtain ⟨h,_,bound⟩ := generate_spec B a valid hw
  obtain ⟨r,z,run,read,eq,hist,_,_,_,_,total⟩ := uniform_solver h
  exact ⟨r,z,run,read,eq,hist,total.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)))⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.orderedEnds_comm
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.endpointsOf_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.supplied_graphRows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.generate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.generate_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.generated_solver

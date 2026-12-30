import URMPostorderPatch

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth
variable {p w b t : ℕ}

/-- An ordered pair of vertex words, both mask bits and a signed score word. -/
abbrev GraphRecord (p w : ℕ) := (BitVec p × BitVec p) × EdgeValue w

def pairHit (x y u v : BitVec p) : Bool :=
  ((same x u).bits && (same y v).bits) || ((same x v).bits && (same y u).bits)

theorem pairHit_eq (x y u v : BitVec p) :
    pairHit x y u v = true ↔ s(x,y) = s(u,v) := by
  simp only [pairHit,Bool.or_eq_true,Bool.and_eq_true,same_bits,Sym2.eq_iff]

/-- Both endpoint orders are tested. Four equality blocks feed two
ANDs and an OR, including when the input words coincide. -/
def rowHit (r : GraphRecord p w) (e : Sym2 (BitVec p)) : Block Bool :=
  ⟨Sym2.lift ⟨pairHit r.1.1 r.1.2,fun u v => by
    apply Bool.eq_iff_iff.mpr
    rw [pairHit_eq,pairHit_eq,Sym2.eq_swap (a := u) (b := v)]⟩ e,
    4*(16*p+1) + 3⟩

theorem rowHit_eq (r : GraphRecord p w) (e : Sym2 (BitVec p)) :
    (rowHit r e).bits = true ↔ s(r.1.1,r.1.2) = e := by
  induction e using Sym2.ind with
  | _ u v => exact pairHit_eq r.1.1 r.1.2 u v

def routeFee (p w : ℕ) := 4*(16*p+1) + 3 + 4*(w+3)

/-- The first matching record wins. Each row is charged for a full
test and a multiplexer over both masks and all score bits. -/
def routeEdge : List (GraphRecord p w) → Sym2 (BitVec p) → Block (EdgeValue w)
  | [],_ => ⟨(false,false,0),0⟩
  | r :: rows,e =>
    let q := routeEdge rows e
    let hit := rowHit r e
    ⟨if hit.bits then r.2 else q.bits,q.gates + (hit.gates + 4*(w+3))⟩

theorem routeEdge_gates (rows : List (GraphRecord p w)) (e : Sym2 (BitVec p)) :
    (routeEdge rows e).gates = rows.length * routeFee p w := by
  induction rows with
  | nil => simp [routeEdge]
  | cons r rows ih => simp only [routeEdge,ih,List.length_cons,Nat.succ_mul,rowHit,routeFee]

/-- Only referenced edges need coverage. Duplicates and opposite
orientations are allowed when they agree on the payload. -/
def Supplied (rows : List (GraphRecord p w)) (a : Input (BitVec p))
    (e : Sym2 (BitVec p)) : Prop :=
  (∃ r ∈ rows, s(r.1.1,r.1.2) = e) ∧
  (∀ r ∈ rows, s(r.1.1,r.1.2) = e → r.2 = edgeInputs w a e)

theorem routeEdge_bits (rows : List (GraphRecord p w)) (a : Input (BitVec p))
    (e : Sym2 (BitVec p)) (ok : Supplied rows a e) :
    (routeEdge rows e).bits = edgeInputs w a e := by
  induction rows with
  | nil =>
    obtain ⟨r,hr,_⟩ := ok.1
    simp at hr
  | cons r rows ih =>
    simp only [routeEdge,rowHit_eq]
    split
    next hit => exact ok.2 r (by simp) hit
    next miss =>
      apply ih
      refine ⟨?_,fun x hx => ok.2 x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨x,hx,eq⟩ := ok.1
      rcases List.mem_cons.mp hx with rfl|mem
      · exact (miss eq).elim
      · exact ⟨x,mem,eq⟩

/-- Compose one scan per edge socket with the three mask
multiplexers. Fixed commands do not scan the graph records. -/
def route (rows : List (GraphRecord p w)) :
    List (Socket (BitVec p) b) → Block (List (Command b w))
  | [] => ⟨[],0⟩
  | .fixed k :: xs => pushCommand ⟨cmd w k,0⟩ (route rows xs)
  | .edge x y e :: xs =>
    let q := routeEdge rows e
    let c := edgeCommand w x y q.bits
    pushCommand ⟨c.bits,c.gates + q.gates⟩ (route rows xs)

theorem route_gates (rows : List (GraphRecord p w)) (xs : List (Socket (BitVec p) b)) :
    (route rows xs).gates = (references xs).length * (12 * kinds b) +
      (references xs).length * rows.length * routeFee p w := by
  induction xs with
  | nil => simp [route,references]
  | cons x xs ih =>
    cases x with
    | fixed k => simp only [route,pushCommand,ih,add_zero,references]
    | edge x y e =>
      simp only [route,pushCommand,ih,edgeCommand_fee,routeEdge_gates,references,
        List.length_cons,Nat.succ_mul,add_mul]
      omega

theorem route_bits (rows : List (GraphRecord p w)) (a : Input (BitVec p))
    (xs : List (Socket (BitVec p) b)) (ok : ∀ e ∈ references xs, Supplied rows a e) :
    (route rows xs).bits = (patch (edgeInputs w a) xs).bits := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | fixed k => simp only [route,patch,pushCommand,ih ok]
    | edge x y e =>
      have hit := routeEdge_bits rows a e (ok e (by simp [references]))
      have tail := ih (fun i hi => ok i (by simp [references,hi]))
      simp only [route,patch,pushCommand,hit,tail]

theorem route_spec {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}
    (rows : List (GraphRecord p w)) (a : Input (BitVec p)) (h : td.SubtreeValid G t)
    (ok : ∀ e ∈ td.introEdges, Supplied rows a e) :
    let z := route rows (sockets t td)
    z.bits = commands w (instructions a t td) ∧ z.bits.length = td.nodeCount ∧
      z.gates = td.introEdges.card * (12 * kinds (t+1)) +
        td.introEdges.card * rows.length * routeFee p w := by
  intro z
  obtain ⟨dom,len,_⟩ := references_exact a h
  have eq : z.bits = (patch (edgeInputs w a) (sockets t td)).bits := by
    apply route_bits
    intro e he
    apply ok
    rw [← dom]
    exact List.mem_toFinset.mpr he
  obtain ⟨out,size,_⟩ := patch_spec w a h
  refine ⟨eq.trans out,(congrArg List.length eq).trans size,?_⟩
  unfold z
  rw [route_gates,len]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.pairHit_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.rowHit_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.routeEdge_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.routeEdge_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.route_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.route_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.route_spec

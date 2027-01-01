import URMDenseOrder

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
open KeyBits KeyBits.Canon URMTreewidth
variable {V α : Type} {w : ℕ}

/-- Read the edge-introduction nodes without computing a union or
sorting the children. Membership ignores repeated occurrences. -/
def occurrences : NiceTD V → List (Sym2 V)
  | .leaf => []
  | .introV _ t => occurrences t
  | .forgetV _ t => occurrences t
  | .introE u v t => s(u,v) :: occurrences t
  | .join l r => occurrences l ++ occurrences r

theorem occurrences_mem [DecidableEq V] (td : NiceTD V) (e : Sym2 V) :
    e ∈ occurrences td ↔ e ∈ td.introEdges := by
  induction td <;> simp_all [occurrences,NiceTD.introEdges]

theorem occurrences_length (td : NiceTD V) : (occurrences td).length ≤ td.nodeCount := by
  induction td <;> simp only [occurrences,NiceTD.nodeCount,List.length_cons,
    List.length_nil,List.length_append] <;> omega

/-- Compare all bits of every occurrence, including on a hit. -/
def present (es : List (Bus w)) (x : Bus w) : Output Bool :=
  chain (fun y => checkField (inferInstance : LinearOrder (Fin w)) y x) es

theorem present_gates (es : List (Bus w)) (x : Bus w) :
    (present es x).gates = es.length*(2*w+2) := by
  let test := fun y => checkField (inferInstance : LinearOrder (Fin w)) y x
  have step (y : Bus w) : (test y).gates = 2*w+1 := by
    unfold test
    rw [checkField_gates,Fintype.card_fin,mul_comm w 2]
  exact chain_gates test es (2*w+1) step

theorem present_iff (p : BitField α w) (es : List α) (x : α) :
    (present (es.map p.bits) (p.bits x)).value = true ↔ x ∈ es := by
  rw [present,chain_iff]
  constructor
  · rintro ⟨y,hy,eq⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have same : z = x := p.inj (funext ((checkField_iff _ _ _).mp eq))
    exact same ▸ hz
  · intro h
    exact ⟨p.bits x,List.mem_map_of_mem h,(checkField_iff _ _ _).mpr (fun _ => rfl)⟩

/-- The result of one comparison chain is shared by every field in
the corresponding record. -/
def markRows (es : List (Bus w)) (tag : α → Bus w) :
    List α → Output (List (Bool × α))
  | [] => ⟨[],0⟩
  | a::xs =>
    let t := markRows es tag xs
    let m := present es (tag a)
    ⟨(m.value,a)::t.value,t.gates+m.gates⟩

theorem markRows_gates (es : List (Bus w)) (tag : α → Bus w) (xs : List α) :
    (markRows es tag xs).gates = xs.length*(es.length*(2*w+2)) := by
  induction xs with
  | nil => simp [markRows]
  | cons a xs ih => simp only [markRows,present_gates,ih,List.length_cons,Nat.succ_mul]

theorem markRows_value (es : List (Bus w)) (tag : α → Bus w) (xs : List α) :
    (markRows es tag xs).value = xs.map (fun a => ((present es (tag a)).value,a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [markRows,List.map_cons,ih]

theorem markRows_spec [DecidableEq V] (td : NiceTD V) (p : BitField (Sym2 V) w)
    (tag : α → Bus w) (row : Sym2 V → α) (h : ∀ e, tag (row e) = p.bits e)
    (xs : List (Sym2 V)) :
    (markRows ((occurrences td).map p.bits) tag (xs.map row)).value =
      xs.map (fun e => (decide (e ∈ td.introEdges),row e)) := by
  rw [markRows_value,List.map_map]
  apply congrArg (fun f : Sym2 V → Bool × α => xs.map f)
  funext e
  have eq : (present ((occurrences td).map p.bits) (tag (row e))).value =
      decide (e ∈ td.introEdges) := by
    apply Bool.eq_iff_iff.mpr
    rw [h,present_iff,occurrences_mem,decide_eq_true_eq]
  exact congrArg (fun b => (b,row e)) eq

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.occurrences_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.occurrences_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.present_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.present_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.markRows_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.markRows_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.markRows_spec

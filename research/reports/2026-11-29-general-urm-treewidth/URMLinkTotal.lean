import URMLinkStreams

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open Assembly Dense Sequential Routing URMTreewidth URMUnrank
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem linked_solver (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (Q D : Finset (Sym2 V)) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let g := (outside E).card
    let x := (linked t B td a Q D).value
    let y := (Dense.answer n g x).out.value
    (y.live = false ↔ ∀ u, ¬ (uniqueAt G a u).Nonempty) ∧
    (y.live = true →
      let u := score n y.data.objective
      (uniqueAt G a u).Nonempty ∧ (∀ v, (uniqueAt G a v).Nonempty → v ≤ u) ∧
      (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
        ((uniqueAt G a u).filter (fun M => M.card = i.val)).card) ∧
      ∀ k : Option ℕ, Q ⊆ E → D ⊆ E →
        InverseOn (numbering E) (walk n g x (sizeBits m k)).project
          (fiber (bySize (uniqueAt G a u) k) Q D)) := by
  simpa only [linked_value,encoded_spec] using Dense.solver valid (edgeCode V) B a hw Q D

theorem link_scale (h : ℕ) {r d q : ℕ} (le : r ≤ d*q) (pos : 1 ≤ q) :
    linkCost h r ≤ linkCost h d * q := by
  calc
    _ ≤ d*q*perWrite h + unitCost h*q :=
      Nat.add_le_add (Nat.mul_le_mul_right _ le) (le_mul_of_one_le_right (Nat.zero_le _) pos)
    _ = _ := by unfold linkCost; ring

def extraLimit (t : ℕ) (td : NiceTD V) :=
  linkCost (Selector.addrWidth td.nodeCount (t+1)) (td.nodeCount*3) * 2^attemptBits (t+1)

theorem extra_bound (t n : ℕ) (td : NiceTD V) : extraGates t n td ≤ extraLimit t td :=
  link_scale (Selector.addrWidth td.nodeCount (t+1)) (Selector.prepare_length t n td) (Nat.succ_le_of_lt (by positivity))

/-- The producer now charges for building and comparing keys.
Only the guard and interpreter costs are added here. -/
def bill {m : ℕ} {α : Type} (g : ℕ) (y : Output (Streams m)) (z : Measured α) :=
  y.gates + (2*g + (y.value.tape.length + z.out.gates + (z.reads+z.writes)))

theorem bill_eq {α : Type} (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (z : Measured α) :
    let n := Nat.log 2 td.introEdges.card + 1 + B
    bill (outside td.introEdges).card (linked t B td a Q D) z =
      extraGates t n td + measured t n td (fromTree t B td a Q D) z := by
  simp only [bill,linked_spec,measured]
  omega

/-- The extra work is linear in the number of records. Both
directions use the same program and include one initial solve. -/
theorem linked_bounds (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) :
    let g := (outside td.introEdges).card
    let n := Nat.log 2 td.introEdges.card + 1 + B
    let y := linked t B td a Q D
    let z := walk n g y.value k
    (∀ i, bill g y (z.unrank i) ≤ extraLimit t td + fullAllowance t B td 9) ∧
    (∀ M, bill g y (z.rank M) ≤ extraLimit t td + fullAllowance t B td 6) := by
  intro g n y z
  have eq : y.value = (fromTree t B td a Q D).value := by
    unfold y
    rw [linked_spec]
  obtain ⟨lo,hi⟩ := prepared_bounds t B td a Q D k
  unfold z
  rw [eq]
  unfold y
  constructor
  · intro i
    rw [bill_eq]
    exact Nat.add_le_add (extra_bound t n td) (lo i)
  · intro M
    rw [bill_eq]
    exact Nat.add_le_add (extra_bound t n td) (hi M)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.linked_solver
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.link_scale
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.extra_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.bill_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.linked_bounds

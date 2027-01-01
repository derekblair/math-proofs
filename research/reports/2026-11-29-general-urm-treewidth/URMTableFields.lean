import URMLinkFields

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon Routing
variable {b n m : ℕ}

/-- The tags determine the two dimensions before the payload is split.
All bounds on the fetched words are proofs, even when the vertex type
is empty. No default vertex or enumerated row bank is needed. -/
def HasRow (p : Payload b) := ∃ u : State b, p = payload u

def firstPort (p : Canon.Pins b n m) (i : Fin m) :=
  let w := fieldWidth b n m
  number w (front w w (p.2.2.1 i))

def secondPort (p : Canon.Pins b n m) (i : Fin m) :=
  let w := fieldWidth b n m
  number w (back w w (p.2.2.1 i))

theorem vertex_number (m : ℕ) (v : Vertex b n) :
    number (fieldWidth b n m) ((vertexField b n m).bits v) =
      (finSumFinEquiv v).val := by
  have cap := field_capacity b n m
  exact number_digits _ (finSumFinEquiv v).val ((finSumFinEquiv v).isLt.trans_le
    (show b+n ≤ 2^fieldWidth b n m by omega))

theorem firstPort_eq (s : Row b n m) (i : Fin m) :
    firstPort (pins s) i = (finSumFinEquiv (s.2.2.1 i).1).val := by
  simp only [firstPort,pins,front_concat,vertex_number]

theorem secondPort_eq (s : Row b n m) (i : Fin m) :
    secondPort (pins s) i = (finSumFinEquiv (s.2.2.1 i).2).val := by
  simp only [secondPort,pins,back_concat,vertex_number]

def Fits (p : Canon.Pins b n m) :=
  (∀ i, firstPort p i < b+n ∧ secondPort p i < b+n) ∧
  ∀ i, number (fieldWidth b n m) (rankBus p i) < Fintype.card (Token b m) + 1

theorem pins_fit (s : Row b n m) : Fits (pins s) := by
  constructor
  · intro i
    rw [firstPort_eq,secondPort_eq]
    exact ⟨Fin.isLt _,Fin.isLt _⟩
  · intro i
    rw [rank_value]
    exact Fin.isLt _

def restore (p : Canon.Pins b n m) (ok : Fits p) : Row b n m :=
  (fun i => p.1 i 0,fun i => p.2.1 i 0,
    fun i => (finSumFinEquiv.symm ⟨firstPort p i,(ok.1 i).1⟩,
      finSumFinEquiv.symm ⟨secondPort p i,(ok.1 i).2⟩),
    fun i => p.2.2.2.1 i 0,
    fun i => ⟨number (fieldWidth b n m) (rankBus p i),ok.2 i⟩)

theorem restore_pins (s : Row b n m) (ok : Fits (pins s)) :
    restore (pins s) ok = s := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_)))
  · funext i
    apply Prod.ext
    · apply finSumFinEquiv.injective
      simp only [restore,Equiv.apply_symm_apply]
      exact Fin.ext (firstPort_eq s i)
    · apply finSumFinEquiv.injective
      simp only [restore,Equiv.apply_symm_apply]
      exact Fin.ext (secondPort_eq s i)
  · funext i
    exact Fin.ext (rank_value s i)

theorem payload_fits (p : Payload b) (ok : HasRow p) :
    Fits ((layout b p.privateCount p.edgeCount).parse p.bits) := by
  obtain ⟨⟨n,m,s⟩,rfl⟩ := ok
  change Fits ((layout b n m).parse ((rowField b n m).bits s))
  rw [parse_row]
  exact pins_fit s

/-- Read every field, including both endpoints in their original
orientation and the rank words at inactive positions. -/
def asState (p : Payload b) (ok : HasRow p) : State b :=
  ⟨p.privateCount,p.edgeCount,restore _ (payload_fits p ok)⟩

theorem asState_eq (p : Payload b) (ok : HasRow p) (u : State b) (eq : p = payload u) :
    asState p ok = u := by
  subst p
  obtain ⟨n,m,s⟩ := u
  have aux (q : Canon.Pins b n m) (h : Fits q) (e : q = pins s) :
      restore q h = s := by
    subst q
    exact restore_pins s h
  exact congrArg (fun r : Row b n m => (⟨n,m,r⟩ : State b))
    (aux _ (payload_fits _ ok) (parse_row s))

theorem asState_payload (p : Payload b) (ok : HasRow p) :
    payload (asState p ok) = p := by
  obtain ⟨u,e⟩ := ok
  exact (congrArg payload (asState_eq p ⟨u,e⟩ u e)).trans e.symm

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.vertex_number
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.firstPort_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.secondPort_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.pins_fit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.restore_pins
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.payload_fits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.asState_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.asState_payload

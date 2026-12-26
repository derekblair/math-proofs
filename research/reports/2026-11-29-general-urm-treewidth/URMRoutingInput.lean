import URMRoutingCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
open Finset URMTreewidth

variable {V : Type} [DecidableEq V] {t : ℕ} {E : Finset (Sym2 V)}

/-- A fixed numbering in either direction suffices. Missing edges
have no input wires and decode to the default socket. -/
def address (f : Fin E.card ≃ ↥E) : Address V E.card :=
  fun e => if h : e ∈ E then some (f.symm ⟨e,h⟩) else none

def loadBank (f : Fin E.card ≃ ↥E) (a : Input V) (n : ℕ) : Bank n E.card :=
  fun i => ⟨decide ((f i).val ∈ a.required),decide ((f i).val ∈ a.allowed),
    biased n (a.weight (f i).val)⟩

def inputBits (f : Fin E.card ≃ ↥E) (a : Input V) (n : ℕ) :=
  (bankLayout n E.card).write (loadBank f a n)

def narrow (E : Finset (Sym2 V)) (a : Input V) : Input V :=
  ⟨a.required ∩ E,a.allowed ∩ E,fun e => if e ∈ E then a.weight e else 0⟩

theorem expand_load (f : Fin E.card ≃ ↥E) (a : Input V) (n : ℕ) :
    expandPorts (address f) (loadBank f a n) = ports (narrow E a) n := by
  have h (e : Sym2 V) : lookup (loadBank f a n) (address f e) =
      Socket.mk (decide (e ∈ (narrow E a).required)) (decide (e ∈ (narrow E a).allowed))
        (biased n ((narrow E a).weight e)) := by
    by_cases he : e ∈ E <;> simp [address,he,lookup,loadBank,narrow]
  simp only [expandPorts,h,ports]

/-- Restricting the ambient functions to the introduced edges loses
no instruction. This also covers a decomposition with no edges. -/
theorem narrow_schedule (a : Input V) (td : NiceTD V) (sub : td.introEdges ⊆ E)
    (g : V → Fin (t+1)) : schedule (narrow E a) td g = schedule a td g := by
  induction td generalizing g with
  | leaf => rfl
  | introV v c ih => rw [schedule,schedule,ih sub]
  | forgetV v c ih => rw [schedule,schedule,ih sub]
  | introE u v c ih =>
    have he : s(u,v) ∈ E := sub (mem_insert_self _ _)
    have tail : c.introEdges ⊆ E := fun _ h => sub (mem_insert_of_mem h)
    rw [schedule,schedule,ih tail]
    simp [narrow,he]
  | join l r il ir =>
    have left : l.introEdges ⊆ E := fun _ h => sub (mem_union_left _ h)
    have right : r.introEdges ⊆ E := fun _ h => sub (mem_union_right _ h)
    rw [schedule,schedule,il left,ir right]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.expand_load
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.narrow_schedule

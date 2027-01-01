import URMReloadPacket

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload
open Sequential (pull)
variable {α : Type} {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]

def startBank (a : Fin b → Bool) (f : Fin q ≃ E) (test : α → List Bool → α × Output Bool)
    (fit : Fintype.card (Pins a E) < 2^d)
    (xs : List Bool) (h : xs = (positions b q).map (live a)) (s : α) :=
  let p := pinTotal d xs
  let r := reload (b+q) (p.value,false,resetStrip d xs)
  have ready : Ready (b+q) r.value := by
    unfold r p
    rw [h]
    exact (maskReady a f fit).loaded
  cycle test r.value ready s ⟨[false],p.gates,1+r.traffic,0⟩

theorem startBank_eq (a : Fin b → Bool) (f : Fin q ≃ E)
    (test : α → List Bool → α × Output Bool) (ref : List Bool → Output Bool)
    (same : ∀ s bits, (test s bits).2 = ref bits)
    (fit : Fintype.card (Pins a E) < 2^d)
    (xs : List Bool) (h : xs = (positions b q).map (live a)) (s : α) :
    (startBank a f test fit xs h s).2 = Align.launch a f ref fit xs h := by
  simp only [startBank,Align.launch,cycle_eq test ref same]

def prime (b w : ℕ) (xs : List Bool) (r : Align.Measured) (hr : r = Align.measure b w xs)
    (f : Fin q ≃ E) (test : α → List Bool → α × Output Bool) (s : α) :=
  let u := Align.enable q r.rev
  let a := (Sequential.pull b xs).value
  let fit := pin_capacity a f (fits_word b b q)
  let z := startBank a f test fit u.1 (by
    unfold u
    rw [hr]
    exact congrArg Prod.fst (Align.measured_mask b w q xs)) s
  (z.1,extraWork u.2 z.2)

theorem prime_eq (b w : ℕ) (xs : List Bool) (r : Align.Measured) (hr : r = Align.measure b w xs)
    (f : Fin q ≃ E) (test : α → List Bool → α × Output Bool) (ref : List Bool → Output Bool)
    (same : ∀ s bits, (test s bits).2 = ref bits) (s : α) :
    (prime b w xs r hr f test s).2 = Align.prime b w xs r hr f ref := by
  simp only [prime,Align.prime,startBank_eq (Sequential.pull b xs).value f test ref same]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.startBank_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Reload.prime_eq

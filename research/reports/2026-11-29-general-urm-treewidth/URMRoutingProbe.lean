import URMRoutingScalar

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
open URMTreewidth URMUnrank Finset

abbrev Probe (m : ℕ) := Bus m → Bus m → Output (Bus (m+1))

variable {n m r : ℕ}

/-- A physical OR and AND per edge, with the old weight bus copied. -/
def condition (b : Bank n m) (q d : Bus m) : Output (Bank n m) :=
  ⟨fun i => ⟨(b i).required || q i,(b i).allowed && d i,(b i).weight⟩,2*m⟩

def probe (n m r : ℕ) (z : Bus (tapeBits n m r)) (x : Bus (spanBits (2+(n+1)) m))
    (w : Bus (n+1)) (k : Bus (m+1)) : Probe m := fun q d =>
  let b := condition ((bankLayout n m).parse x) q d
  let y := evalBits n m r z ((bankLayout n m).write b.value)
  let c := scalar w k y.value
  ⟨c.value,b.gates + y.gates + c.gates⟩

def probePrice (n m r : ℕ) := 2*m + price n m r + scalarPrice n m

theorem probe_gates (n m r : ℕ) (z : Bus (tapeBits n m r)) (x : Bus (spanBits (2+(n+1)) m))
    (w : Bus (n+1)) (k : Bus (m+1)) (q d : Bus m) :
    (probe n m r z x w k q d).gates = probePrice n m r := by
  simp only [probe,evalBits_gates,scalar_gates,condition,probePrice]

variable {V : Type} [DecidableEq V] {E : Finset (Sym2 V)}

def flags (f : Fin E.card ≃ ↥E) (Q : Finset (Sym2 V)) : Bus E.card :=
  fun i => decide ((f i).val ∈ Q)

theorem condition_load (f : Fin E.card ≃ ↥E) (a : Input V) (n : ℕ)
    (Q D : Finset (Sym2 V)) :
    (condition (loadBank f a n) (flags f Q) (flags f D)).value =
      loadBank f (restrictInput a Q D) n := by
  funext i
  simp [condition,loadBank,flags,restrictInput]

/-- Only extra requirements on introduced edges are admitted.
The allowed mask can be arbitrary. -/
def Represents (f : Fin E.card ≃ ↥E) (p : Probe E.card)
    (c : Finset (Sym2 V) → Finset (Sym2 V) → ℕ) :=
  ∀ Q D, Q ⊆ E → number (E.card+1) (p (flags f Q) (flags f D)).value = c Q D

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.probe_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.condition_load

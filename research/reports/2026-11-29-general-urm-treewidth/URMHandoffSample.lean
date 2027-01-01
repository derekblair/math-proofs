import URMHandoffStep
import URMFusedExecute

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Linker.Producer
variable {w h n m : ℕ}

def sample (b : ℕ) : ℕ → MachineBits w h n m → Reading w h n m
  | 0, z => idle z
  | i+1, z =>
    let a := advance b z
    let r := sample b i a.1.1.1
    (((r.1.1.1,a.1.1.2+r.1.1.2),a.1.2+r.1.2),a.2+r.2)

/-- The simulation works on an arbitrary description prefix.
The reference counters include the unused part of a drain. -/
theorem sample_eq (b i : ℕ) (z : MachineBits w h n m) :
    report (sample b i z) = Fused.sample b i (project z) := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    rw [sample,Fused.sample,← advance_eq]
    simp only [report] at ih ⊢
    rw [← ih]

def boot (buf : Buffer w h n m) (s : List Bool) : MachineBits w h n m :=
  let p := putPair false false ⟨[],[]⟩
  (.down buf s p.live p.free ⟨[],[]⟩ ⟨0,0,4,0,0⟩,[])

theorem boot_eq (buf : Buffer w h n m) (s : List Bool) :
    project (boot buf s) = (Returns.boot buf s [] [] ⟨[],[]⟩,[]) := rfl

theorem generated {b k : ℕ} (o : Outline b k) (i : ℕ) (tail : List Bool)
    (buf : Buffer ((k+1)+(k+1)) h n m) :
    let s := (Spool.generate n m o tail).out
    report (sample b i (boot buf s)) =
      Attach.sample b i (Returns.boot buf s [] [] ⟨[],[]⟩,[]) := by
  simp only [sample_eq,boot_eq,Fused.sample_generated]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.sample_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.boot_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.generated

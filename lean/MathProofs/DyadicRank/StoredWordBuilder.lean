import MathProofs.DyadicRank.StoredWordCompile
import MathProofs.DyadicRank.StoredNetSupply

/-! Prepare the two list orientations outside the prime loop. No
rank, pivot sequence or input weights are arguments to this builder. -/
noncomputable section
namespace DyadicRank.StoredWord
open StoredJet (Program)
open Route (Input)
open Radix.PrimeTape (Entry)
variable {n p b r : ℕ}

def build (o : Order (Fin n)) (N : Input n) (p b : ℕ) : Entry → Program n p × ℕ :=
  let B := (StoredBuild.prepare N).1
  fun q =>
    letI : Fact q.val.Prime := ⟨q.property⟩
    let z := compile (p := p) q.val b N B (depth o) o.vertices 0 (fun _ => [])
    (StoredNet.program z.1,z.2)

theorem build_spec (o : Order (Fin n)) (N : Input n) (p : ℕ) (q : Entry)
    (hq : q.val ≤ 2^b) :
    letI : Fact q.val.Prime := ⟨q.property⟩
    (build o N p b q).1 = StoredNet.builder n p b o N q ∧
    (build o N p b q).2 ≤ StoredPivot.fees q.val N (depth o) o.vertices * rate b := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨he,hc⟩ := compile_spec (p := p) hq N (StoredBuild.prepare N).1
    (depth o) o.vertices 0 (fun _ => [])
  exact ⟨congrArg StoredNet.program he,hc⟩

def builder (n p b : ℕ) : StoredPad.Builder n p := fun o N =>
  let F := build o N p b
  fun q => (F q).1

theorem supplies (n b : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    StoredPad.Supplies (builder n p b) r (StoredNet.allowance n p b) b := by
  intro o N hn ha q hq ho
  simp only [builder,(build_spec o N p q hq).1]
  exact StoredNet.supplies n b hr hp o N hn ha q hq ho

end DyadicRank.StoredWord

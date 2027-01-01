import URMForestWordInput
import URMStreamReturnLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Linker Linker.Producer Sequential

/-- The script writer runs once. Supply its bits directly to the
postorder reader and charge its gates, list and return traffic and decisions. -/
def framedAt (t B N q m k : ℕ) (c : Readout (Outline (t+1) k)) :
    Tally (Readout (Prepared m)) :=
  let n := Nat.log 2 m + 1 + B
  let d := readDense (k+1) q n c.rest
  let g := d.value.value.length - m
  let p := (Stream.wordProduce n m c.value).val
  let a := p.value
  let w := a.value.script []
  let z := Stream.Returns.link t N g m (pairs c.value) d.value.value w.1
  let result : Prepared m :=
    ⟨z.value.value,g,a.value.gates+d.value.gates,w.2+z.value.reads,a.value.visits⟩
  ⟨⟨result,d.rest,c.reads+d.reads⟩,a.gates+p.gates+z.gates,
    a.traffic+z.traffic,a.control+p.tests+z.control⟩

theorem framedAt_eq (t B N q m k : ℕ) (c : Readout (Outline (t+1) k))
    (le : Stream.Returns.nodes (description (Nat.log 2 m + 1 + B) m c.value) ≤ N) :
    let p := (Stream.wordProduce (Nat.log 2 m + 1 + B) m c.value).val
    let a := finishSlotted t B N q m k c p.value
    let tree := openTree c.value
    let H := Stream.Frames.headers (description (Nat.log 2 m + 1 + B) m c.value)
    let D := total (fun _ => 1) tree
    framedAt t B N q m k c =
      ⟨a.value,a.gates+p.gates+total (TableTape.Raw.nodeCost m) tree,a.traffic+4*H+8*D,
        a.control+p.tests+total (TableTape.Raw.nodeTests m) tree+H+2*D⟩ := by
  let d := readDense (k+1) q (Nat.log 2 m + 1 + B) c.rest
  have h := (Stream.Returns.link_script t N (d.value.value.length-m) m c.value
    d.value.value le []).1
  dsimp only [d] at h
  simp only [framedAt,finishSlotted,Stream.wordProduce_eq,h] <;> congr 1 <;> omega

def framedLimit (b : ℕ) := Stream.arithmeticLimit b + TableTape.Raw.gateLimit b

/-- Scratch transfers and moves add at most sixteen per node and
twenty-four per visit. All description decisions still fit two tape lengths. -/
theorem framedAt_bound (t B N q m k : ℕ) (c : Readout (Outline (t+1) k))
    (le : Stream.Returns.nodes (description (Nat.log 2 m + 1 + B) m c.value) ≤ N) :
    let b := t+1
    let z := framedAt t B N q m k c
    let p := z.value.value
    let D := total (fun _ => 1) (openTree c.value)
    let slots := D * TableTape.layerLimit b
    z.gates ≤ p.visits * (visitLimit b + framedLimit b) +
      TableTape.widthLimit b * (D * 2^(attemptBits b+attemptBits b)) ∧
    z.traffic ≤ p.visits * CodeGen.trafficLimit b + slots * TableTape.transfers b +
      (16*D + 24*p.visits) ∧
    z.control ≤ p.visits * 7 + slots * TableTape.insertTests b + p.transfers := by
  let n := Nat.log 2 m + 1 + B
  let d := readDense (k+1) q n c.rest
  let a := (Stream.wordProduce n m c.value).val
  let w := a.value.value.script []
  let z := Stream.Returns.link t N (d.value.value.length-m) m (pairs c.value) d.value.value w.1
  obtain ⟨cap,gates,traffic,control⟩ := Stream.wordProduce_bound n m c.value
  have h := Stream.Returns.link_script t N (d.value.value.length-m) m c.value d.value.value le []
  have tests : z.control ≤ w.2+z.value.reads := by
    simpa only [z,w,a,Stream.wordProduce_eq] using h.2
  have marks : z.traffic ≤ 16*total (fun _ => 1) (openTree c.value) + 24*a.value.value.visits := by
    simp only [z,w,a,Stream.wordProduce_eq,h.1]
    simp only [Stream.produce_eq,Stream.reference,build_eq,storedResult,groups_spec]
    exact Stream.Returns.motion n m c.value
  have more : z.gates ≤ a.value.value.visits * TableTape.Raw.gateLimit (t+1) := by
    simp only [z,w,a,Stream.wordProduce_eq,h.1]
    simp only [Stream.produce_eq,Stream.reference,build_eq,storedResult,groups_spec]
    exact TableTape.Raw.total_visits m (openTree c.value)
  have bill {x y z v r s u e : ℕ} (h₁ : x ≤ v*r) (h₂ : y ≤ v*s+u) (h₃ : z ≤ v*e) :
      x+y+z ≤ v*(r+(s+e))+u := by
    rw [mul_add,mul_add]
    omega
  exact ⟨bill gates cap more,Nat.add_le_add traffic marks,Nat.add_le_add control tests⟩

def framedRead (t B N q m : ℕ) (xs : List Bool) : Tally (Allocation.Run m) :=
  let z := slotInput t N q xs
  let k := Nat.log 2 q
  let c := readOutline t k N z.1
  let a := framedAt t B N q m k c
  ⟨⟨a.value,z.2⟩,a.gates,a.traffic,a.control⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.framedAt_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.framedAt_bound

import URMForestGather
import URMForestPresence

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
open URMForestLift.Reduction.Output (slot unindex)
variable {v m d : ℕ}

def privateBits (a keep : Fin v → Bool) : Output (Fin v → Bool) :=
  ⟨fun i => keep i && Bool.xor (a i) true,2*v⟩

theorem privateBits_spec (B W : Finset (Fin v)) :
    (privateBits (maskBits B) (maskBits W)).value = maskBits (W \ B) := by
  have flip (b : Bool) : Bool.xor b true = true ↔ ¬ b = true := by cases b <;> decide
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [privateBits,maskBits,Bool.and_eq_true,flip,decide_eq_true_eq,mem_sdiff]

/-- Both counts run at every port, including discarded occurrences.
Only membership in the whole bag controls the tag and the switch. -/
def renamePort (a p : Fin v → Bool) (x : Bus d) : Output (Bus (d+2)) :=
  let tag := present a (fun i => digits d i.val) x
  let left := belowWord a x
  let right := belowWord p x
  let z := selectBus (d+1) tag.value left.value right.value
  ⟨Fin.cases tag.value z.value,left.gates+right.gates+tag.gates+z.gates⟩

def portPrice (v d : ℕ) := 2*belowPrice v d + v*(2*d+3) + 3*(d+1)

theorem renamePort_gates (a p : Fin v → Bool) (x : Bus d) :
    (renamePort a p x).gates = portPrice v d := by
  simp only [renamePort,belowWord_gates,present_gates,selectBus,portPrice,two_mul]

theorem bagTag (B : Finset (Fin v)) (fit : v < 2^d) (x : Fin v) :
    (present (maskBits B) (fun i => digits d i.val) (digits d x.val)).value = true ↔ x ∈ B := by
  unfold maskBits
  rw [present_iff B (fun i => i.val) (fun i => i.isLt.trans fit)
    x.val (x.isLt.trans fit)]
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := mem_image.mp h
    exact (Fin.ext eq : j = x) ▸ hj
  · exact fun h => mem_image.mpr ⟨x,h,rfl⟩

theorem belowWord_mem (S : Finset (Fin v)) (fit : v < 2^d) (x : ↥S) :
    (belowWord (maskBits S) (digits d x.val.val)).value =
      digits (d+1) ((S.orderIsoOfFin rfl).symm x).val := by
  have h := belowWord_at S fit ((S.orderIsoOfFin rfl).symm x)
  rw [unindex S x] at h
  exact h

/-- Interpret a tagged address only if it fits the indicated block.
The checks here express the domain of the interpretation. -/
def readPort (b n : ℕ) (x : Bus (d+2)) : Option (Vertex b n) :=
  let i := number (d+1) (fun j => x j.succ)
  if x 0 then
    if h : i < b then some (.inl ⟨i,h⟩) else none
  else
    if h : i < n then some (.inr ⟨i,h⟩) else none

theorem readPort_left {b n : ℕ} (fit : b < 2^(d+1)) (i : Fin b) :
    readPort (d := d) b n (Fin.cases true (digits (d+1) i.val)) = some (.inl i) := by
  simp only [readPort,Fin.cases_zero,Fin.cases_succ,if_true,
    number_digits _ _ (i.isLt.trans fit),dif_pos i.isLt] <;> rfl

theorem readPort_right {b n : ℕ} (fit : n < 2^(d+1)) (i : Fin n) :
    readPort (d := d) b n (Fin.cases false (digits (d+1) i.val)) = some (.inr i) := by
  simp only [readPort,Fin.cases_zero,Fin.cases_succ,Bool.false_eq_true,if_false,
    number_digits _ _ (i.isLt.trans fit),dif_pos i.isLt] <;> rfl

theorem renamePort_spec (B : Finset (Fin v)) (t : URMForestLift.Reduction.Tree (Fin m) (Fin v))
    (fit : v < 2^d) (x : ↥t.vertices) :
    readPort B.card (t.vertices \ B).card
      (renamePort (maskBits B) (maskBits (t.vertices \ B)) (digits d x.val.val)).value =
        some (slot B t x) := by
  have tag := bagTag B fit x.val
  simp only [renamePort,selectBus_spec,slot]
  by_cases h : x.val ∈ B
  · have eq := belowWord_mem B fit ⟨x.val,h⟩
    rw [tag.mpr h,if_pos rfl,dif_pos h,eq]
    exact readPort_left ((mask_size B).trans_lt (wider_fit fit)) _
  · have no (b : Bool) : ¬ b = true → b = false := by cases b <;> decide
    have eq := belowWord_mem (t.vertices \ B) fit ⟨x.val,mem_sdiff.mpr ⟨x.property,h⟩⟩
    rw [no _ (mt tag.mp h),if_neg Bool.false_ne_true,dif_neg h,eq]
    exact readPort_right ((mask_size (t.vertices \ B)).trans_lt (wider_fit fit)) _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.privateBits_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.renamePort_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.bagTag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.belowWord_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.readPort_left
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.readPort_right
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.renamePort_spec

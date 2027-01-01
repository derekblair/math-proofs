import URMRosterTarget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits
open Sequential.Serial Sequential.Serial.Ribbon Sequential.Serial.Ribbon.Raw.Storage
open Sequential.Serial.Ribbon.Raw.Storage.Decision

/-- The widened target is also the template for the initial zero.
The seed fork returns it on the same head for the final comparison. -/
def target (xs : List Probe) (x : Probe) :=
  let t := pulses x.word xs [] 0
  let v := extend x.word
  let k := Sieve.seedHeads ⟨v.1,[]⟩
  let r := replay t.1 k.2.1.live t.2
  compareAll r.1 k.1.live false (r.2+v.2+k.2.2)

def targetFee (h d : ℕ) := h*(96*d+57)+2+(28*d+7)+(18*(d+1)+3)+8*(d+1)+3

def dense (xs : List Probe) := fold Probe.active (target xs) xs

def densityFee (h d : ℕ) := h*(targetFee h d+13)+2

variable {b q d : ℕ} (a : Fin b → Bool) (w : Token b q → Bus d)

theorem target_eq (i : Token b q) :
    let xs := (positions b q).map (probe (live a) w)
    target xs (probe (live a) w i) = ((paddedAt a w i).value,targetFee (b+q) d) := by
  have e := replay_eq (live a) w (w i) (positions b q) [] 0
  simp only [replay,zero_add,(positions_spec b q).2.2] at e
  intro xs
  change target ((positions b q).map (probe (live a) w)) ⟨live a i,List.ofFn (w i)⟩ = _
  simp only [target,extend_eq,Sieve.seedHeads_eq,zero_digits,e,compare_eq,
    Bool.false_or,paddedAt,equalWord,targetFee,forkFee]
  <;> rfl

def proposal (z : Fin (b+q) → Bus d) :=
  (positions b q).map (probe (live a) (fun x => z (finSumFinEquiv x)))

theorem density_eq (z : Fin (b+q) → Bus d) :
    dense (proposal a z) = ((paddedDensity a z).value,densityFee (b+q) d) := by
  unfold dense proposal paddedDensity densityFee
  apply Roster.masked
  · intro i; rfl
  · exact target_eq a _

theorem density_le (h d : ℕ) : densityFee h d ≤ 32*paddedCost h d + 2 := by
  unfold densityFee targetFee paddedCost
  rw [mul_left_comm 32 h]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add 32,Nat.mul_add 32,Nat.mul_add 32,mul_left_comm 32 h]
  have z := Nat.mul_le_mul_left h
    (show 96*d+57 ≤ 32*(6*d+1+5*(d+1)) by omega)
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.target_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.density_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.density_le

import URMForestAddress
import URMCanonSelect

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset KeyBits.Canon
variable {n d : ℕ}

/-- The enable bit distinguishes the zero identifier from an absent
command. Make the hit array available for both clearing and reading. -/
def nameCommand (d : ℕ) : Option (Fin n) → Bool × Bus d
  | none => (false,zero d)
  | some i => (true,digits d i.val)

def clearNames (a : Fin n → Bool) (x : Bool × Bus d) : Output (Bus n × Bus n) :=
  let eq := fun i : Fin n => equalWord (digits d i.val) x.2
  let hit := fun i => x.1 && (eq i).value
  ⟨(hit,fun i => Bool.xor (hit i) true && a i),∑ i, ((eq i).gates+3)⟩

theorem clearNames_gates (a : Fin n → Bool) (x : Bool × Bus d) :
    (clearNames a x).gates = n*(2*d+4) := by
  simp only [clearNames,equalWord_gates,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
    Fintype.card_fin] <;> rfl

theorem equalName (fit : n < 2^d) (i j : Fin n) :
    (equalWord (digits d i.val) (digits d j.val)).value = true ↔ i = j := by
  rw [equalWord_spec]
  constructor
  · intro h
    have eq := congrArg (number d) h
    rw [number_digits _ _ (i.isLt.trans fit),number_digits _ _ (j.isLt.trans fit)] at eq
    exact Fin.ext eq
  · rintro rfl
    rfl

theorem clearNames_hit (fit : n < 2^d) (a : Fin n → Bool) (i j : Fin n) :
    (clearNames a (nameCommand d (some i))).value.1 j = true ↔ j = i := by
  simp only [clearNames,nameCommand,Bool.true_and,equalName fit]

theorem clearNames_none (a : Fin n → Bool) (d : ℕ) :
    (clearNames a (nameCommand d (none : Option (Fin n)))).value.2 = a := by
  funext i
  simp [clearNames,nameCommand]

theorem clearNames_some (s : Finset (Fin n)) (fit : n < 2^d) (i : Fin n) :
    (clearNames (maskBits s) (nameCommand d (some i))).value.2 = maskBits (s.erase i) := by
  have flip (b : Bool) : Bool.xor b true = true ↔ ¬ b = true := by cases b <;> decide
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [clearNames,nameCommand,maskBits,Bool.true_and,Bool.and_eq_true,flip,
    equalName fit,decide_eq_true_eq,mem_erase,ne_eq]

def readHit (hit : Bus n) (x : Fin n → Bus d) :=
  chooseBits (fun i => ⟨hit i,0⟩) x (univ.sort (· ≤ ·))

theorem readHit_gates (hit : Bus n) (x : Fin n → Bus d) :
    (readHit hit x).gates = n*(3*d) := by
  unfold readHit
  rw [chooseBits_gates (fun i => ⟨hit i,0⟩) x 0 (fun _ => rfl)]
  simp

theorem readHit_some (fit : n < 2^d) (a : Fin n → Bool) (i : Fin n) (x : Fin n → Bus d) :
    (readHit (clearNames a (nameCommand d (some i))).value.1 x).value = x i := by
  let h := (clearNames a (nameCommand d (some i))).value.1
  refine chooseBits_min (fun j => ⟨h j,0⟩) x (univ.sort (· ≤ ·)) i
    (pairwise_sort univ (· ≤ ·)) (by simp) ?_ ?_
  · exact (clearNames_hit fit a i i).mpr rfl
  · intro j hj
    exact le_of_eq ((clearNames_hit fit a i j).mp hj).symm

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.clearNames_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.equalName
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.clearNames_hit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.clearNames_none
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.clearNames_some
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.readHit_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.readHit_some

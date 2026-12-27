import URMForestAddress
import URMCanonSelect

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset KeyBits.Canon
variable {n d w : ℕ}

/-- One address match and enable gate per candidate. The word muxes
are independent for each padded output and each data column. -/
def hitAt (a : Fin n → Bool) (p : Fin n → Bus (d+1)) (j i : Fin n) : Output Bool :=
  let e := equalWord (p i) (digits (d+1) j.val)
  ⟨a i && e.value,e.gates+1⟩

def gatherColumn (a : Fin n → Bool) (p : Fin n → Bus (d+1)) (x : Fin n → Bus w) :
    Output (Fin n → Bus w) :=
  let z := fun j => chooseBits (hitAt a p j) x (univ.sort (· ≤ ·))
  ⟨fun j => (z j).value,∑ j, (z j).gates⟩

def gatherPrice (n d w : ℕ) := n*(n*(2*(d+1)+2+3*w))

theorem gatherColumn_gates (a : Fin n → Bool) (p : Fin n → Bus (d+1)) (x : Fin n → Bus w) :
    (gatherColumn a p x).gates = gatherPrice n d w := by
  have cell (j i : Fin n) : (hitAt a p j i).gates = 2*(d+1)+2 := by
    simp only [hitAt,equalWord_gates] <;> rfl
  have line (j : Fin n) :
      (chooseBits (hitAt a p j) x (univ.sort (· ≤ ·))).gates = n*(2*(d+1)+2+3*w) := by
    rw [chooseBits_gates _ _ _ (cell j)]
    simp
  simp only [gatherColumn,line,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
    Fintype.card_fin,gatherPrice]

theorem wider_fit (fit : n < 2^d) : n < 2^(d+1) := by
  rw [pow_succ]
  omega

/-- Each enabled source has one destination. No disabled source can
overwrite a live output, including the output at address zero. -/
theorem hitAt_iff (s : Finset (Fin n)) (fit : n < 2^d) (j i : Fin n) :
    (hitAt (maskBits s) (addresses d (maskBits s)).value.1 j i).value = true ↔
      ∃ k : Fin s.card, s.orderEmbOfFin rfl k = i ∧ padIndex s k = j := by
  have atName (k : Fin s.card) :
      (addresses d (maskBits s)).value.1 (s.orderEmbOfFin rfl k) = digits (d+1) k.val :=
    belowWord_at s fit k
  simp only [hitAt,Bool.and_eq_true,equalWord_spec]
  constructor
  · rintro ⟨onBit,eq⟩
    have mem : i ∈ s := of_decide_eq_true onBit
    let k := (s.orderIsoOfFin rfl).symm ⟨i,mem⟩
    have name : s.orderEmbOfFin rfl k = i := URMForestLift.Reduction.Output.unindex s ⟨i,mem⟩
    have read := atName k
    rw [name,eq] at read
    have small : k.val < 2^(d+1) := (padIndex s k).isLt.trans (wider_fit fit)
    have val := congrArg (number (d+1)) read
    rw [number_digits _ _ (j.isLt.trans (wider_fit fit)),
      number_digits _ _ small] at val
    exact ⟨k,name,Fin.ext val.symm⟩
  · rintro ⟨k,rfl,rfl⟩
    exact ⟨decide_eq_true (s.orderEmbOfFin_mem rfl k),atName k⟩

theorem gatherColumn_at (s : Finset (Fin n)) (fit : n < 2^d) (x : Fin n → Bus w)
    (j : Fin s.card) :
    (gatherColumn (maskBits s) (addresses d (maskBits s)).value.1 x).value (padIndex s j) =
      x (s.orderEmbOfFin rfl j) := by
  refine chooseBits_min (hitAt (maskBits s) (addresses d (maskBits s)).value.1 (padIndex s j))
    x (univ.sort (· ≤ ·)) (s.orderEmbOfFin rfl j) (pairwise_sort univ (· ≤ ·)) (by simp) ?_ ?_
  · exact (hitAt_iff s fit _ _).mpr ⟨j,rfl,rfl⟩
  · intro i hi
    obtain ⟨k,rfl,h⟩ := (hitAt_iff s fit _ _).mp hi
    have eq : k = j := Fin.ext (congrArg Fin.val h)
    exact le_of_eq (congrArg (s.orderEmbOfFin rfl) eq.symm)

theorem gatherColumn_pad (s : Finset (Fin n)) (fit : n < 2^d) (x : Fin n → Bus w)
    (j : Fin n) (out : s.card ≤ j.val) :
    (gatherColumn (maskBits s) (addresses d (maskBits s)).value.1 x).value j = zero w := by
  let test := hitAt (maskBits s) (addresses d (maskBits s)).value.1 j
  have miss (i : Fin n) : ¬ (test i).value = true := by
    intro h
    obtain ⟨k,_,eq⟩ := (hitAt_iff s fit j i).mp h
    have same : k.val = j.val := congrArg Fin.val eq
    exact (not_lt_of_ge out) (same ▸ k.isLt)
  have empty (xs : List (Fin n)) : (chooseBits test x xs).value = zero w := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [chooseBits,selectBus_spec,if_neg (miss i),ih]
  exact empty (univ.sort (· ≤ ·))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.gatherColumn_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.wider_fit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.hitAt_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.gatherColumn_at
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.gatherColumn_pad

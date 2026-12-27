import URMCodeSweep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Finset
variable {I : Type} {d : ℕ}

/-- Pay for every test, including its AND with the tail result. -/
def checkAll (test : I → Output Bool) : List I → Output Bool
  | [] => ⟨true,0⟩
  | i::xs =>
    let h := test i
    let t := checkAll test xs
    ⟨h.value && t.value,t.gates+(h.gates+1)⟩

theorem checkAll_iff (test : I → Output Bool) (xs : List I) (full : ∀ i, i ∈ xs) :
    (checkAll test xs).value = true ↔ ∀ i, (test i).value = true := by
  have aux (ys : List I) :
      (checkAll test ys).value = true ↔ ∀ i ∈ ys, (test i).value = true := by
    induction ys with
    | nil => simp [checkAll]
    | cons i ys ih => simp [checkAll,ih]
  exact (aux xs).trans ⟨fun h i => h i (full i),fun h i _ => h i⟩

theorem checkAll_gates (test : I → Output Bool) (xs : List I) (k : ℕ)
    (cost : ∀ i, (test i).gates = k) :
    (checkAll test xs).gates = xs.length*(k+1) := by
  induction xs with
  | nil => simp [checkAll]
  | cons i xs ih => simp only [checkAll,ih,cost,List.length_cons,Nat.succ_mul]

variable [Fintype I]

def fixedAt (d : ℕ) (xs : List I) (z : I → Bus d) (i : I) : Output Bool :=
  let count := rankCount (fun _ => true) z (z i) xs
  let hit := equalWord count.value (highZero d (z i))
  ⟨hit.value,count.gates+hit.gates⟩

theorem code_fit (room : Fintype.card I < 2^d) (c : Code I) (i : I) :
    (c i).val < 2^d := (Nat.le_of_lt_succ (c i).isLt).trans_lt room

theorem fixedAt_iff [DecidableEq I] (xs : List I) (nd : xs.Nodup)
    (all : xs.toFinset = univ) (room : Fintype.card I < 2^d) (c : Code I) (i : I) :
    (fixedAt d xs (pinDigits d c) i).value = true ↔ indexRank c i = c i := by
  have len : xs.length < 2^(d+1) := by
    rw [← List.toFinset_card_of_nodup nd,all,card_univ]
    exact wider_fit room
  have eq := rankCount_spec (fun _ : I => true) (fun j => (c j).val) (c i).val xs
    (code_fit room c) (code_fit room c i) nd len
  have yes : true = true ↔ True := iff_of_true rfl trivial
  simp only [all,yes,true_and] at eq
  simp only [fixedAt,pinDigits,equalWord_spec,eq,highZero_digits (code_fit room c i)]
  change digits (d+1) (indexRank c i).val = digits (d+1) (c i).val ↔ _
  constructor
  · intro h
    have same := congrArg (number (d+1)) h
    rw [number_digits _ _ (wider_fit (code_fit room (indexRank c) i)),
      number_digits _ _ (wider_fit (code_fit room c i))] at same
    exact Fin.ext same
  · intro h
    rw [h]

def densityCost (p d : ℕ) :=
  p * (p*(6*d+1+5*(d+1)) + (2*(d+1)+1) + 1)

theorem density_gates (d : ℕ) (xs : List I) (z : I → Bus d) :
    (checkAll (fixedAt d xs z) xs).gates = densityCost xs.length d := by
  unfold densityCost
  apply checkAll_gates
  intro i
  simp only [fixedAt,rankCount_gates,equalWord_gates]

variable {b q : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E)

def density (d : ℕ) (z : Pins a E → Bus d) :=
  let xs := pinList a f
  checkAll (fixedAt d xs z) xs

theorem pinList_mem (i : Pins a E) : i ∈ pinList a f :=
  (active_mem _ i).mpr (layout_mem a f i)

theorem density_iff (room : Fintype.card (Pins a E) < 2^d) (c : Code (Pins a E)) :
    (density a f d (pinDigits d c)).value = true ↔ indexRank c = c := by
  obtain ⟨nd,all,_⟩ := pinList_spec a f
  simp only [density,checkAll_iff _ _ (pinList_mem a f),fixedAt_iff _ nd all room]
  exact ⟨fun h => funext h,fun h => congrFun h⟩

theorem density_price (d : ℕ) (z : Pins a E → Bus d) :
    (density a f d z).gates = densityCost (Fintype.card (Pins a E)) d := by
  simp only [density,density_gates,(pinList_spec a f).2.2]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.checkAll_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.checkAll_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.code_fit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.fixedAt_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.density_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pinList_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.density_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.density_price

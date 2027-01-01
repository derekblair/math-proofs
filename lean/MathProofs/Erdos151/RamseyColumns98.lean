import MathProofs.Erdos151.RamseyPeel98

/-! Compute a row signature by intersecting the signatures of the
singletons in the row. The decomposition test checks the original
mask of each row, without assuming a width bound. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Peel98

theorem union_sig (a b : ℕ) (ts : List (ℕ × ℕ)) :
    signatureAt 7 (a ||| b) ts = signatureAt 7 a ts &&& signatureAt 7 b ts := by
  induction ts with
  | nil => simp [signatureAt]
  | cons t ts ih =>
    have z : t.1 &&& (a ||| b) = 0 ↔ t.1 &&& a = 0 ∧ t.1 &&& b = 0 := by
      simp [Nat.and_or_distrib_left]
    apply Nat.eq_of_testBit_eq
    intro i
    have one (j : ℕ) : (1 : ℕ).testBit j = decide (0 = j) :=
      Nat.testBit_two_pow (n := 0) (m := j)
    cases i with
    | zero =>
      by_cases p : t.2 = 7 <;> by_cases q : t.1 &&& a = 0 <;>
        by_cases r : t.1 &&& b = 0 <;>
          simp [signatureAt,z,p,q,r]
    | succ i =>
      simp only [signatureAt,ih,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft]
      split_ifs <;> simp [one]

abbrev Columns := List (ℕ × ℕ)

def compose (x top : ℕ) : Columns → ℕ × ℕ
  | [] => (0,top)
  | (a,b) :: cs =>
    let v := compose x top cs
    if x &&& a == 0 then v else (a ||| v.1, b &&& v.2)

variable {g : List ℕ} {top : ℕ} {cs : Columns}

def correct (g : List ℕ) (top : ℕ) (cs : Columns) : Bool :=
  (signatureAt 7 0 (largest g 7) == top) &&
  (cs.all fun z => signatureAt 7 z.1 (largest g 7) == z.2)

def complete (g : List ℕ) (top : ℕ) (cs : Columns) : Bool :=
  (rows g).all fun z => (compose z.1 top cs).1 == z.1

def columnTag (top : ℕ) (cs : Columns) (x : ℕ) := (compose x top cs).2

theorem tags (ok : correct g top cs = true) (all : complete g top cs = true) :
    ∀ x ∈ (rows g).map Prod.fst, signatureAt 7 x (largest g 7) = columnTag top cs x := by
  intro x i
  obtain ⟨z,j,rfl⟩ := List.mem_map.mp i
  have eq : (compose z.1 top cs).1 = z.1 := eq_of_beq (List.all_eq_true.mp all _ j)
  unfold columnTag
  conv => lhs; arg 2; rw [← eq]
  clear eq all
  unfold correct at ok
  obtain ⟨base,col⟩ := Bool.and_eq_true_iff.mp ok
  clear ok
  induction cs with
  | nil => exact eq_of_beq base
  | cons a cs ih =>
    rw [List.all_cons] at col
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp col
    rw [compose]
    split
    · exact ih v
    simp only [union_sig,ih v,eq_of_beq u]

end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Peel98

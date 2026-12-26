import MathProofs.DyadicRank.WordProjection

/-! One shared list of feeds followed by laid mixed-radix reconstruction. -/
noncomputable section
namespace DyadicRank.Bits
open Sparse Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Pass the same prime prefix to the shared feeds and each recovery. -/
def tableUsing (α b B : ℕ) (s : Finset I) (qs : List ℕ)
    (run : ℕ → Matrix I s ℕ × ℕ) : Matrix I s ℤ × ℕ :=
  let runs := qs.map fun p => (p,run p)
  let feeds := runs.map fun r => (r.1,r.2.1)
  let entries := fun (x : I) (y : s) => Radix.recover b (b*qs.length+1) B
    (fun p => (entryResidue x y feeds p).val) qs
  (Matrix.of fun x y => (entries x y).1,
    (runs.map fun r => r.2.2).sum + Fintype.card I*s.card*tableEntryLaid b qs.length α)

def uniformTable (α : ℕ) (R : I → Finset J) (s : Finset I) : Matrix I s ℤ × ℕ :=
  let b := wordWidth (s.card+1) (limit J)
  let k := Nat.clog 2 (limit J+1)
  let B := radius J s.card
  tableUsing α b B s (moduli 1 B) (fun p => uniformFeed b k p R s)

def uniformBudget (a d b k ℓ α : ℕ) :=
  ℓ * (d*d*(4*(b+1)*k) + (b+22*d^3*perCube b k) +
    a*(d*(4*(b+1)*k)+d*(d*macCost b))) +
    a*d*(2*((23*ℓ*ℓ+25*ℓ+1)*perCube b k)+(α+1)*(3*ℓ+1))

theorem uniformTable_spec (α : ℕ) (R : I → Finset J) (s : Finset I) :
    let b := wordWidth (s.card+1) (limit J)
    let k := Nat.clog 2 (limit J+1)
    let qs := moduli 1 (radius J s.card)
    (uniformTable α R s).1 = numerator R s ∧
      (uniformTable α R s).2 ≤ uniformBudget (Fintype.card I) s.card b k qs.length α := by
  let b := wordWidth (s.card+1) (limit J)
  let k := Nat.clog 2 (limit J+1)
  let B := radius J s.card
  let qs := moduli 1 B
  obtain ⟨_,_,hp,_⟩ := moduli_spec 1 B Nat.one_pos
  simp only [uniformTable,tableUsing,List.map_map,Function.comp_def]
  constructor
  · ext x y
    exact congrArg Prod.fst (recoverAny_spec R s x y)
  · unfold uniformBudget
    apply Nat.add_le_add
    · have h (p : ℕ) (hm : p ∈ qs) := (uniformFeed_spec b p (hp p hm).1
        (prime_fits_of _ _ _ _ (radius_le J s.card) hm) R s).2
      generalize hl : moduli 1 (radius J s.card) = l
      have hs : l ⊆ qs := hl ▸ List.Subset.refl _
      clear hl
      induction l with
      | nil => simp
      | cons p l ih =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
        exact Nat.add_le_add (ih (fun _ hm => hs (List.mem_cons_of_mem _ hm)))
          (h p (hs List.mem_cons_self))
    · apply Nat.mul_le_mul_left
      exact (tableEntryLaid_le b qs.length α).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (tableEntryColumns_le b k qs.length)) _)

end DyadicRank.Bits

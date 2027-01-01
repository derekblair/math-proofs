import MathProofs.DyadicRank.StoredWordNodes

/-! Each field can retain different rows. Repeat the sum over
that field's actual cuts before comparing with the logical schedule. -/
noncomputable section
namespace DyadicRank.StoredStream
open Radix
open Route (Input)
variable {n q : ℕ} [Fact q.Prime]

def pass (q : ℕ) [Fact q.Prime] (N : Input n) : ℕ → List (Fin n) → ℕ
  | 0, _ => 0
  | d+1, vs =>
    let l := left vs
    let r := right vs
    pass q N d l + pass q N d r +
      access q N l.toFinset r.toFinset + access q N r.toFinset l.toFinset

theorem pass_le (N : Input n) (d : ℕ) (vs : List (Fin n)) :
    pass q N d vs ≤ StoredPivot.fees q N d vs * (readRate n+width n) := by
  induction d generalizing vs with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    simp only [pass,StoredPivot.fees,add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ih _) (ih _))
      (access_le N _ _)) (access_le N _ _)

def rounds (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n) :=
  (σ.run 2 (requests B)).1.attach.map fun q : {q // q ∈ (σ.run 2 (requests B)).1} =>
    letI : Fact q.val.Prime := ⟨certified σ 2 B StoredFast.odd_pos q.val q.property⟩
    pass q.val N (depth o) o.vertices

theorem rounds_le (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n) :
    (rounds σ B o N).sum ≤ (StoredPivot.rounds σ B o N).sum * (readRate n+width n) := by
  unfold rounds StoredPivot.rounds
  rw [← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro a _
  let : Fact a.val.Prime := ⟨certified σ 2 B StoredFast.odd_pos a.val a.property⟩
  exact pass_le (q := a.val) N (depth o) o.vertices

end DyadicRank.StoredStream

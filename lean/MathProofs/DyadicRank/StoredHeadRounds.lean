import MathProofs.DyadicRank.StoredHeadCut

/-! Accumulate the costs on each field's own pools. No assumption
of a common rank or pivot set across the screened primes. -/
noncomputable section
namespace DyadicRank.StoredHead
open Radix
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n q : ℕ} [Fact q.Prime] {N : Input n} {d : Bank}

def pass (b q : ℕ) [Fact q.Prime] (d : Bank) (N : Input n) : ℕ → List (Fin n) → ℕ
  | 0, _ => 0
  | h+1, vs =>
    let l := left vs
    let r := right vs
    pass b q d N h l + pass b q d N h r + cut b q d N l r + cut b q d N r l

theorem pass_le (hd : capacity N ≤ d.size) (b h : ℕ) (vs : List (Fin n)) :
    pass b q d N h vs ≤ StoredPivot.fees q N h vs * access N := by
  induction h generalizing vs with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    simp only [pass,StoredPivot.fees,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ih _) (ih _))
      (cut_le hd b _ _)) (cut_le hd b _ _)

def rounds (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n) (d : Bank) :=
  (σ.run 2 (requests B)).1.attach.map fun a : {x // x ∈ (σ.run 2 (requests B)).1} =>
    letI : Fact a.val.Prime := ⟨certified σ 2 B StoredFast.odd_pos a.val a.property⟩
    pass (StoredFast.oddBits 2 B) a.val d N (depth o) o.vertices

theorem rounds_le (hd : capacity N ≤ d.size) (σ : PrimeTable.Screening) (B : ℕ)
    (o : Order (Fin n)) :
    (rounds σ B o N d).sum ≤ (StoredPivot.rounds σ B o N).sum * access N := by
  unfold rounds StoredPivot.rounds
  rw [← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro a _
  let : Fact a.val.Prime := ⟨certified σ 2 B StoredFast.odd_pos a.val a.property⟩
  exact pass_le (q := a.val) hd _ (depth o) o.vertices

end DyadicRank.StoredHead

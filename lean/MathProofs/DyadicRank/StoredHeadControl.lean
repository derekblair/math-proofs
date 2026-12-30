import MathProofs.DyadicRank.StoredHeadFamily
import MathProofs.DyadicRank.FermatRec

/-! Each internal node pays for two selectors, including nodes
with an empty shore. Even their full count is linear in the order. -/
noncomputable section
namespace DyadicRank.StoredHead
open Radix
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n : ℕ} {N : Input n} {d : Bank}

theorem controls_eq (f h : ℕ) : controls f h + 2*f = 2^h*(2*f) := by
  induction h with
  | zero => simp [controls]
  | succ h ih =>
    rw [controls,pow_succ]
    calc
      _ = (controls f h + 2*f)*2 := by ring
      _ = _ := by rw [ih]; ring

theorem choices_le (o : Order (Fin n)) (p : ℕ) :
    let h := depth o
    choices n p h ≤ 2*n*(2*decisionFee (precision n p (envelope n h)) p) := by
  dsimp only
  rw [depth,Arena.length_eq]
  cases n with
  | zero => simp [choices,controls]
  | succ n =>
    unfold choices
    exact ((Nat.le_add_right _ _).trans_eq (controls_eq _ _)).trans
      (Nat.mul_le_mul_right _ (Fermat.two_pow_clog_lt (Nat.succ_pos n)).le)

def tests (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n) (p : ℕ) (d : Bank) :=
  let F := build o N p (StoredFast.oddBits 2 B) d
  (σ.run 2 (requests B)).1.attach.map fun a : {x // x ∈ (σ.run 2 (requests B)).1} =>
    (F ⟨a.val,certified σ 2 B StoredFast.odd_pos a.val a.property⟩).2

theorem tests_eq (hd : capacity N ≤ d.size) (σ : PrimeTable.Screening) (B : ℕ)
    (o : Order (Fin n)) (p : ℕ) :
    (tests σ B o N p d).sum = requests B * choices n p (depth o) := by
  simp only [tests,build_eq hd,List.map_const',List.sum_replicate,List.length_attach,
    PrimeTape.Shift.supplied σ 2 B StoredFast.odd_pos,Nat.nsmul_eq_mul]

end DyadicRank.StoredHead

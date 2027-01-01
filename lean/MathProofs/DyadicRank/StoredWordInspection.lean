import MathProofs.DyadicRank.StoredWordMask
import MathProofs.DyadicRank.StoredBuildVisits

/-! Use the complete projection inspection schedule, including
one path allowance for a header even on two empty lists. The
second orientation exchanges the directory arguments. -/
noncomputable section
namespace DyadicRank.StoredStream
open Finset
open StoredBuild (Lists)
open StoredCut (span)
open Route (Input Panel Tables)
variable {n q : ℕ} [Fact q.Prime]

def paths (B : Lists n) (P Q : Panel n) (s : Finset (Fin n)) :=
  ∑ x ∈ s, (width n+1+(select P (B.rows x)).2+(select Q (B.cols x)).2)

theorem paths_eq (B : Lists n) (P Q : Panel n) (s : Finset (Fin n)) :
    paths B P Q s = (∑ x ∈ s, StoredBuild.width B x)*(width n+1) := by
  rw [paths,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [select_cost,select_cost,StoredBuild.width]
  ring

def inspection (q : ℕ) [Fact q.Prime] (N : Input n) (B : Lists n) (p : ℕ) :
    (d : ℕ) → List (Fin n) → Tables n d → ℕ → ℕ
  | 0, _, _, _ => 0
  | d+1, vs, T, k =>
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    let i := (StoredPivot.strip (ZMod q) N s t).length
    let j := (StoredPivot.strip (ZMod q) N t s).length
    inspection q N B p d (left vs) T.ll (k+i) +
      inspection q N B p d (right vs) T.rr (k+j) +
      (paths B T.lr T.rl vs.toFinset + paths B T.rl T.lr vs.toFinset)*(p*(span k i+span k j))

theorem inspection_eq (N : Input n) (B : Lists n) (p d : ℕ) (vs : List (Fin n))
    (T : Tables n d) (k : ℕ) :
    inspection q N B p d vs T k = StoredBuild.visits q N B p d vs k * (width n+1) := by
  induction d generalizing vs k with
  | zero => exact (Nat.zero_mul _).symm
  | succ d ih =>
    simp only [inspection,ih,paths_eq,StoredBuild.visits]
    ring

end DyadicRank.StoredStream

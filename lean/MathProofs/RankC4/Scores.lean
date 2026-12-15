import MathProofs.RankC4.Frame
import MathProofs.RankC4.Correlation

/-! Row participation scores. The bin at one works in every characteristic,
since the sum of two binary entries is one exactly when they differ. -/
noncomputable section
namespace RankC4
open Finset
open scoped Classical

variable {X Y K : Type}

def common (A : Adj X Y) (i k : X) := (A k).filter fun j => j ∈ A i

lemma mem_common {A : Adj X Y} {i k : X} {j : Y} :
    j ∈ common A i k ↔ j ∈ A k ∧ j ∈ A i := mem_filter

lemma common_comm (A : Adj X Y) (i k : X) : common A i k = common A k i := by
  ext
  simp [common, and_comm]

def fall (n : ℕ) := n * (n - 1)

def load [Fintype X] (A : Adj X Y) (i : X) : ℕ :=
  ∑ k, if i ≠ k then fall (common A i k).card else 0

def quad (z : ℤ) := z * (z - 2)

lemma quad_double (n : ℕ) : quad (2 * n) = 4 * (fall n : ℤ) := by
  cases n <;> simp [quad, fall]
  ring

variable [Field K] [Fintype K] {t : ℕ}

def delta (g : Label K t → ℤ) (u v : Label K t) := g u + g v - g (v + u)

/-- Three correlations supply all rows of the expanded quadratic. -/
def score (a g : Label K t → ℤ) (u : Label K t) : ℤ :=
  quad (g u) * (∑ v, a v) + (∑ v, a v * quad (g v)) +
  2 * g u * (∑ v, a v * g v) + corr a (fun x => g x ^ 2) u +
  (2 - 2 * g u) * corr a g u - 2 * corr (fun v => a v * g v) g u

theorem score_eq (a g : Label K t → ℤ) (u : Label K t) :
    score a g u = ∑ v, a v * quad (delta g u v) := by
  simp only [score, corr_eq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold quad delta
  ring

namespace Frame

variable (b : Frame K X Y) [Fintype Y]

def ones (u : Label K b.dim) : ℤ := hist b.dim (freq b.right) u 1

theorem diff (A : Adj X Y) (h : b.Exact A) (i k : X) :
    delta b.ones (b.left i) (b.left k) = 2 * (common A i k).card := by
  have hg (x : X) (j : Y) :
      dot (b.left x) (b.right j) = if j ∈ A x then 1 else 0 := h x j
  have hh (j : Y) : dot (b.left k + b.left i) (b.right j) =
      dot (b.left k) (b.right j) + dot (b.left i) (b.right j) := by
    rw [dot_comm, dot_add, dot_comm (b.right j), dot_comm (b.right j)]
  have hc : (common A i k).card = ∑ j : Y, if j ∈ A k ∧ j ∈ A i then 1 else 0 := by
    simp only [← card_filter]
    congr 1
    ext j
    simp [common]
  simp only [delta, ones, observed, hh, hg, hc, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : j ∈ A i <;> by_cases hk : j ∈ A k <;> simp [hi, hk]

variable [Fintype X]

def adjusted (i : X) : ℤ :=
  score (freq b.left) b.ones (b.left i) - quad (delta b.ones (b.left i) (b.left i))

theorem adjusted_eq (A : Adj X Y) (h : b.Exact A) (i : X) :
    b.adjusted i = 4 * (load A i : ℤ) := by
  rw [adjusted, score_eq, group b.left (fun v => quad (delta b.ones (b.left i) v))]
  have e : quad (delta b.ones (b.left i) (b.left i)) =
      ∑ k : X, if i = k then quad (delta b.ones (b.left i) (b.left k)) else 0 := by simp
  rw [e, ← sum_sub_distrib, load, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hi : i = k <;> simp [hi, b.diff A h, quad_double]

def counts (i : X) : ℕ := (b.adjusted i).toNat / 4

theorem counts_eq (A : Adj X Y) (h : b.Exact A) : b.counts = load A := by
  funext i
  rw [counts, b.adjusted_eq A h]
  omega

end Frame
end RankC4

import MathProofs.DyadicRank.ExclusionTree
import MathProofs.DyadicRank.TreeLayout

/-! Charge the memory traffic and loop control of the exclusion product.
Each split reads the two child products and the two stored determinant
words and writes their two products. It reads both again and writes the
product of the split. A leaf of the order tree writes the empty product
one. On every level of the order tree these entries have total length
at most the exclusion weight. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Route Batch
variable {n : ℕ}

/-- Bit lengths of the entries accessed while forming the exclusion
product, in order. -/
def exclusionLog : (d : ℕ) → (vs : List (Fin n)) → Forest d vs → List ℕ
  | 0, _, _ => [1]
  | d+1, vs, f =>
    let a := product d (left vs) f.1
    let b := product d (right vs) f.2.1
    let x := (readInt f.2.2.1.divisor).natAbs
    let y := (readInt f.2.2.2.divisor).natAbs
    exclusionLog d (left vs) f.1 ++ exclusionLog d (right vs) f.2.1 ++
      [Batch.bits a, Batch.bits b, Batch.bits (a*b), Batch.bits x, Batch.bits y,
        Batch.bits (x*y), Batch.bits (a*b), Batch.bits (x*y), Batch.bits (a*b*(x*y))]

theorem exclusionLog_sum (d : ℕ) (vs : List (Fin n)) (f : Forest d vs) :
    (exclusionLog d vs f).sum ≤ (4 * d + 1) * exclusionWeight d vs f := by
  induction d generalizing vs with
  | zero => simp [exclusionLog, exclusionWeight]
  | succ d ih =>
    have il := ih (left vs) f.1
    have ir := ih (right vs) f.2.1
    have ha := bits_product d (left vs) f.1
    have hb := bits_product d (right vs) f.2.1
    simp only [exclusionLog, exclusionWeight, List.sum_append, List.sum_cons, List.sum_nil]
    generalize product d (left vs) f.1 = a at ha ⊢
    generalize product d (right vs) f.2.1 = b at hb ⊢
    generalize (readInt f.2.2.1.divisor).natAbs = x
    generalize (readInt f.2.2.2.divisor).natAbs = y
    generalize exclusionWeight d (left vs) f.1 = wl at il ha ⊢
    generalize exclusionWeight d (right vs) f.2.1 = wr at ir hb ⊢
    generalize (exclusionLog d (left vs) f.1).sum = sl at il ⊢
    generalize (exclusionLog d (right vs) f.2.1).sum = sr at ir ⊢
    have hab := bits_mul a b
    have hxy := bits_mul x y
    have habxy := bits_mul (a*b) (x*y)
    have e : (4 * (d+1) + 1) * (wl + wr + (Batch.bits x + Batch.bits y)) =
        (4 * d + 1) * wl + (4 * d + 1) * wr + 4 * (wl + wr) +
          (4 * d + 5) * (Batch.bits x + Batch.bits y) := by ring
    have h₄ : 4 * (Batch.bits x + Batch.bits y) ≤ (4 * d + 5) * (Batch.bits x + Batch.bits y) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [e]
    omega

theorem exclusionLog_length (d : ℕ) (vs : List (Fin n)) (f : Forest d vs) :
    (exclusionLog d vs f).length + 9 = 10 * 2^d := by
  induction d generalizing vs with
  | zero => simp [exclusionLog]
  | succ d ih =>
    have il := ih (left vs) f.1
    have ir := ih (right vs) f.2.1
    simp only [exclusionLog, List.length_append, List.length_cons, List.length_nil, pow_succ]
    omega

/-- The exclusion product with layout charges: the multiplications of
`exclusionCost`, one unit per bit of every accessed entry plus an
address of `A` bits per access, and one control step per node of the
order tree. -/
def exclusionLaid (μ : ℕ → ℕ) (A : ℕ) (d : ℕ) (vs : List (Fin n)) (f : Forest d vs) :=
  exclusionCost μ d vs f + ((exclusionLog d vs f).sum + A * (exclusionLog d vs f).length) +
    (2 * 2^d - 1)

/-- An implemented multiplication stays within the layout charge. -/
theorem exclusionRun_laid {μ : ℕ → ℕ} (m : Multiplier μ) (A d : ℕ) (vs : List (Fin n))
    (f : Forest d vs) :
    (exclusionRun m d vs f).2 + ((exclusionLog d vs f).sum + A * (exclusionLog d vs f).length) +
      (2 * 2^d - 1) ≤ exclusionLaid μ A d vs f := by
  have := (exclusionRun_spec m d vs f).2
  unfold exclusionLaid
  omega

theorem exclusionLaid_le {μ : ℕ → ℕ} (hμ : Rate μ) (A d : ℕ) (vs : List (Fin n))
    (f : Forest d vs) :
    exclusionLaid μ A d vs f ≤ 3 * d * μ (exclusionWeight d vs f) +
      ((4 * d + 1) * exclusionWeight d vs f + A * (10 * 2^d)) + 2 * 2^d := by
  have h₁ := exclusionCost_le hμ d vs f
  have h₂ := exclusionLog_sum d vs f
  have h₃ : A * (exclusionLog d vs f).length ≤ A * (10 * 2^d) :=
    Nat.mul_le_mul_left A (by have := exclusionLog_length d vs f; omega)
  unfold exclusionLaid
  omega

/-- Forming the exclusion product from the archive, including its
traffic and control, costs at most `3Hμ(W)+(4H+1)W` plus `A` address bits
for each of at most `10·2^H` accesses and `2·2^H` control steps, where `W`
is the packed host and payload bound plus one bit per leaf. -/
theorem exclusion_laid {μ : ℕ → ℕ} (hμ : Rate μ) (A : ℕ) (o : Order (Fin n)) (N : Input n)
    (r : ℕ) (hr : bounded (Sparse.host N) r (depth o) o.vertices) :
    let a := Arena.compile o N
    let v := restore n a
    let z := prepare (shared n) v.mem (depth o) o.vertices v.root
    let W := (2*setup n (Arena.entries N)+3)*word n (Arena.entries N) +
      capacity n r (height n) n + 2^height n
    product (depth o) o.vertices z.saved = Sparse.common N (depth o) o.vertices ∧
    exclusionLaid μ A (depth o) o.vertices z.saved ≤
      3 * height n * μ W + ((4 * height n + 1) * W + A * (10 * 2^height n)) +
        2 * 2^height n := by
  intro a v z W
  have hW : W = (2*setup n (Arena.entries N)+3)*word n (Arena.entries N) +
      capacity n r (height n) n + 2^height n := rfl
  have e : Ready o N v := (compiled o N).1
  refine ⟨product_eq e.tree, (exclusionLaid_le hμ A _ _ _).trans ?_⟩
  have h₁ := exclusionWeight_le (depth o) o.vertices z.saved
  have h₂ : sizeBits a + storage (depth o) o.vertices z.saved ≤
      (2*setup n (Arena.entries N)+3)*word n (Arena.entries N) + capacity n r (height n) n :=
    retained o N r hr
  have hw : exclusionWeight (depth o) o.vertices z.saved ≤
      (2*setup n (Arena.entries N)+3)*word n (Arena.entries N) + capacity n r (height n) n +
        2^depth o := by omega
  generalize exclusionWeight (depth o) o.vertices z.saved = X at hw ⊢
  rw [depth_eq o] at hw ⊢
  rw [← hW] at hw
  have m₁ : 3 * height n * μ X ≤ 3 * height n * μ W := Nat.mul_le_mul_left _ (hμ.mono hw)
  have m₂ : (4 * height n + 1) * X ≤ (4 * height n + 1) * W := Nat.mul_le_mul_left _ hw
  omega

end DyadicRank.Cache

import MathProofs.DyadicRank.ReadTree
import MathProofs.DyadicRank.ForestSpace
import MathProofs.DyadicRank.RemainderTree

/-! Charge the multiplications that form the exclusion product from the
stored determinant words. The product follows the order tree. Its leaf
weight is at most the persistent payload plus one bit per leaf. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Route Batch
variable {n : ℕ}

/-- Determinant bit lengths, with one bit for each empty product at depth zero. -/
def exclusionWeight : (d : ℕ) → (vs : List (Fin n)) → Forest d vs → ℕ
  | 0, _, _ => 1
  | d+1, vs, f =>
    exclusionWeight d (left vs) f.1 + exclusionWeight d (right vs) f.2.1 +
      (Batch.bits (readInt f.2.2.1.divisor).natAbs + Batch.bits (readInt f.2.2.2.divisor).natAbs)

/-- Three multiplications per split, as in `product`. -/
def exclusionCost (μ : ℕ → ℕ) : (d : ℕ) → (vs : List (Fin n)) → Forest d vs → ℕ
  | 0, _, _ => 0
  | d+1, vs, f =>
    let a := product d (left vs) f.1
    let b := product d (right vs) f.2.1
    let x := (readInt f.2.2.1.divisor).natAbs
    let y := (readInt f.2.2.2.divisor).natAbs
    exclusionCost μ d (left vs) f.1 + exclusionCost μ d (right vs) f.2.1 +
      (μ (Batch.bits a + Batch.bits b) + μ (Batch.bits x + Batch.bits y) +
        μ (Batch.bits (a*b) + Batch.bits (x*y)))

theorem bits_product (d : ℕ) (vs : List (Fin n)) (f : Forest d vs) :
    Batch.bits (product d vs f) ≤ exclusionWeight d vs f := by
  induction d generalizing vs with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [product, exclusionWeight]
    exact (bits_mul _ _).trans (Nat.add_le_add ((bits_mul _ _).trans (Nat.add_le_add (ih _ _) (ih _ _)))
      (bits_mul _ _))

private theorem step {μ : ℕ → ℕ} (hμ : Rate μ) (d wl wr a b x y cl cr : ℕ)
    (ha : Batch.bits a ≤ wl) (hb : Batch.bits b ≤ wr) (il : cl ≤ 3*d*μ wl) (ir : cr ≤ 3*d*μ wr) :
    cl + cr + (μ (Batch.bits a + Batch.bits b) + μ (Batch.bits x + Batch.bits y) +
      μ (Batch.bits (a*b) + Batch.bits (x*y))) ≤
      3*(d+1)*μ (wl + wr + (Batch.bits x + Batch.bits y)) := by
  have hab := bits_mul a b
  have hxy := bits_mul x y
  set W := wl + wr + (Batch.bits x + Batch.bits y)
  have m₁ : μ (Batch.bits a + Batch.bits b) ≤ μ W := hμ.mono (by omega)
  have m₂ : μ (Batch.bits x + Batch.bits y) ≤ μ W := hμ.mono (by omega)
  have m₃ : μ (Batch.bits (a*b) + Batch.bits (x*y)) ≤ μ W := hμ.mono (by omega)
  have hs : μ wl + μ wr ≤ μ W := (hμ.super _ _).trans (hμ.mono (by omega))
  have h₃ := Nat.mul_le_mul_left (3 * d) hs
  have e : 3 * (d+1) * μ W = 3 * d * μ W + 3 * μ W := by ring
  rw [e]
  rw [mul_add] at h₃
  omega

theorem exclusionCost_le {μ : ℕ → ℕ} (hμ : Rate μ) (d : ℕ) (vs : List (Fin n)) (f : Forest d vs) :
    exclusionCost μ d vs f ≤ 3 * d * μ (exclusionWeight d vs f) := by
  induction d generalizing vs with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    simp only [exclusionCost, exclusionWeight]
    exact step hμ d _ _ _ _ _ _ _ _ (bits_product d _ _) (bits_product d _ _)
      (ih (left vs) f.1) (ih (right vs) f.2.1)

/-- The exclusion product formed by an implemented multiplication, with the
cells of the three products at each split. -/
def exclusionRun {μ : ℕ → ℕ} (m : Multiplier μ) : (d : ℕ) → (vs : List (Fin n)) → Forest d vs → ℕ × ℕ
  | 0, _, _ => (1, 0)
  | d+1, vs, f =>
    let A := exclusionRun m d (left vs) f.1
    let B := exclusionRun m d (right vs) f.2.1
    let P := m.mul A.1 B.1
    let Q := m.mul (readInt f.2.2.1.divisor).natAbs (readInt f.2.2.2.divisor).natAbs
    let R := m.mul P.1 Q.1
    (R.1, A.2 + B.2 + (P.2 + Q.2 + R.2))

theorem exclusionRun_spec {μ : ℕ → ℕ} (m : Multiplier μ) (d : ℕ) (vs : List (Fin n))
    (f : Forest d vs) :
    (exclusionRun m d vs f).1 = product d vs f ∧ (exclusionRun m d vs f).2 ≤ exclusionCost μ d vs f := by
  induction d generalizing vs with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨a₁, a₂⟩ := ih (left vs) f.1
    obtain ⟨b₁, b₂⟩ := ih (right vs) f.2.1
    obtain ⟨p₁, p₂⟩ := m.mul_spec (product d (left vs) f.1) (product d (right vs) f.2.1)
    obtain ⟨q₁, q₂⟩ := m.mul_spec (readInt f.2.2.1.divisor).natAbs (readInt f.2.2.2.divisor).natAbs
    simp only [exclusionRun, exclusionCost, product]
    rw [a₁, b₁, p₁, q₁]
    obtain ⟨r₁, r₂⟩ := m.mul_spec (product d (left vs) f.1 * product d (right vs) f.2.1)
      ((readInt f.2.2.1.divisor).natAbs * (readInt f.2.2.2.divisor).natAbs)
    exact ⟨r₁, by omega⟩

theorem divisor_bits {I : Type} [DecidableEq I] (b : Board n I) :
    Batch.bits (readInt b.divisor).natAbs ≤ boardBits b := by
  have hv : (b.divisor : ℕ) < 2^(spanBits n (keys b.ids).card) * 2 := by
    simpa [pow_succ] using b.divisor.isLt
  have hx : (readInt b.divisor).natAbs < 2^(spanBits n (keys b.ids).card) * 2 := by
    unfold readInt
    omega
  refine (bits_le (lt_of_lt_of_eq hx (pow_succ 2 _).symm)).trans ?_
  unfold boardBits
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)

theorem exclusionWeight_le (d : ℕ) (vs : List (Fin n)) (f : Forest d vs) :
    exclusionWeight d vs f ≤ storage d vs f + 2^d := by
  induction d generalizing vs with
  | zero => simp [exclusionWeight, storage]
  | succ d ih =>
    simp only [exclusionWeight, storage, pow_succ]
    have := ih (left vs) f.1
    have := ih (right vs) f.2.1
    have := divisor_bits f.2.2.1
    have := divisor_bits f.2.2.2
    omega

/-- Forming the exclusion product from the stored words costs at most
three multiplication charges per level of the order tree, each on the
packed host and payload bound plus one bit per leaf. -/
theorem exclusion_le {μ : ℕ → ℕ} (hμ : Rate μ) (o : Order (Fin n)) (N : Input n) (r : ℕ)
    (hr : bounded (Sparse.host N) r (depth o) o.vertices) :
    let a := Arena.compile o N
    let v := restore n a
    let z := prepare (shared n) v.mem (depth o) o.vertices v.root
    product (depth o) o.vertices z.saved = Sparse.common N (depth o) o.vertices ∧
    exclusionCost μ (depth o) o.vertices z.saved ≤
      3 * height n * μ ((2*setup n (Arena.entries N)+3)*word n (Arena.entries N) +
        capacity n r (height n) n + 2^height n) := by
  intro a v z
  have e : Ready o N v := (compiled o N).1
  refine ⟨product_eq e.tree, (exclusionCost_le hμ _ _ _).trans ?_⟩
  have h₁ := exclusionWeight_le (depth o) o.vertices z.saved
  have h₂ : sizeBits a + storage (depth o) o.vertices z.saved ≤
      (2*setup n (Arena.entries N)+3)*word n (Arena.entries N) + capacity n r (height n) n :=
    retained o N r hr
  have hw : exclusionWeight (depth o) o.vertices z.saved ≤
      (2*setup n (Arena.entries N)+3)*word n (Arena.entries N) + capacity n r (height n) n +
        2^depth o := by omega
  generalize exclusionWeight (depth o) o.vertices z.saved = W at hw ⊢
  rw [depth_eq o] at hw ⊢
  exact Nat.mul_le_mul_left _ (hμ.mono hw)

end DyadicRank.Cache

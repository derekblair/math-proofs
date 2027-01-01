import MathProofs.DyadicRank.StoredUniformRectangle
import MathProofs.DyadicRank.StoredPivotQuota

/-! Apply the heap price at the actual modular strip lengths. The
empty-coordinate shortcut is valid for a nonempty partition. Both
orientations and both descendant calls enter the space sum. -/
noncomputable section
namespace DyadicRank.StoredUniform
open MomentGrid (rankScale)
open StoredPivot (strip strip_spec)
open Route (Input)
open MomentLocal (quota)
variable {n q r p h : ℕ} [Fact q.Prime]

def cross (x y p R : ℕ) := if R = 0 then 0 else body x y p R

def bodies (q : ℕ) [Fact q.Prime] (N : Input n) (p : ℕ) : ℕ → List (Fin n) → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, vs, k =>
    let l := left vs
    let u := right vs
    let i := (strip (ZMod q) N l.toFinset u.toFinset).length
    let j := (strip (ZMod q) N u.toFinset l.toFinset).length
    bodies q N p d l (k+i) + bodies q N p d u (k+j) +
      cross l.length u.length p (k+2*i) + cross u.length l.length p (k+2*j)

theorem cross_le {R : ℕ} (hp : 3 ≤ p) (hw : R ≤ (h+2)*r) (x y : ℕ) :
    cross x y p R ≤ (x+y)*((h+2)^p*rankScale r p)*rate p := by
  unfold cross
  split
  · exact Nat.zero_le _
  · exact body_le (by omega) hp hw _ _

theorem bodies_le (N : Input n) (hp : 3 ≤ p) (d : ℕ) (vs : List (Fin n)) (k : ℕ)
    (ha : bounded (Sparse.host N) r d vs) (hk : k+(d+1)*r ≤ (h+2)*r) :
    bodies q N p d vs k ≤ 2*d*vs.length*((h+2)^p*rankScale r p)*rate p := by
  induction d generalizing vs k with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    obtain ⟨hi,hj,hl,hu⟩ := Sparse.split_bounds ha
    let l := left vs
    let u := right vs
    let i := (strip (ZMod q) N l.toFinset u.toFinset).length
    let j := (strip (ZMod q) N u.toFinset l.toFinset).length
    have hx : i ≤ r := (strip_spec (q := q) N _ _).1.trans hi
    have hy : j ≤ r := (strip_spec (q := q) N _ _).1.trans hj
    rw [Nat.succ_mul (d+1),Nat.succ_mul d] at hk
    have h₁ := ih l (k+i) hl (by rw [Nat.succ_mul]; omega)
    have h₂ := ih u (k+j) hu (by rw [Nat.succ_mul]; omega)
    have h₃ := cross_le (r := r) (h := h) (R := k+2*i) hp (by omega) l.length u.length
    have h₄ := cross_le (r := r) (h := h) (R := k+2*j) hp (by omega) u.length l.length
    rw [bodies]
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) h₄).trans_eq ?_
    have he : vs.length = l.length+u.length := by
      rw [← List.length_append]
      exact congrArg List.length (join vs).symm
    rw [he]
    ring

theorem root_le (o : Order (Fin n)) (N : Input n) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) :
    bodies q N p (depth o) o.vertices 0 ≤
      quota n (Arena.entries N) r p * (2*depth o*(depth o+2)^p*rate p) := by
  have ht := bodies_le (q := q) (h := depth o) N hp _ _ 0 ha
    (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ (by omega))
  rw [Arena.length_eq] at ht
  have hh : n*rankScale r p ≤ quota n (Arena.entries N) r p :=
    (Nat.mul_le_mul_right _ (Nat.le_succ n)).trans (Nat.le_add_left _ _)
  refine ht.trans ?_
  calc
    _ = n*rankScale r p*(2*depth o*(depth o+2)^p*rate p) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hh

end DyadicRank.StoredUniform

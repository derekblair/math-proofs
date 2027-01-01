import MathProofs.DyadicRank.StoredCutDirectCoords

/-! Compare the tuple expansion and direct evaluation before
compiling a rectangle. Both choices pay the same coordinate bound.
The comparison uses only the shape, independently of input values. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset Hier
open scoped Classical
variable {I K V : Type} [CommRing K] {s t : Finset V} {c : V → ℕ} {p R : ℕ}

def volume (S p R : ℕ) := min (R^p) ((S+1)*R)

def hybridCost (s t : Finset V) (c : V → ℕ) (p R : ℕ) :=
  ((∑ x ∈ s, c x)+(∑ y ∈ t, c y))*(p*R) +
    (s.card+t.card+1)*volume (s.card+t.card) p R*(4*p+10)

theorem directLimit (a b p : ℕ) (hr : 1 ≤ R) :
    1+a*(1+b*(3+p*(2*R+2)+1)+1) ≤ (a+b+1)*((a+b+1)*R)*(4*p+10) := by
  have rate : 3+p*(2*R+2)+1 ≤ R*(4*p+10) := by
    have h := Nat.mul_le_mul_left p (show 2*R+2 ≤ 2*R+2*R by omega)
    calc
      _ ≤ 10*R + p*(2*R+2*R) := by omega
      _ = _ := by ring
  have low : 2 ≤ R*(4*p+10) := (show 2 ≤ 3+p*(2*R+2)+1 by omega).trans rate
  have inner : 1+b*(3+p*(2*R+2)+1)+1 ≤ (b+1)*(R*(4*p+10)) := by
    rw [Nat.succ_mul b]
    have h := Nat.mul_le_mul_left b rate
    omega
  calc
    _ ≤ (a+1)*((b+1)*(R*(4*p+10))) := by
      rw [Nat.succ_mul a]
      have h := Nat.mul_le_mul_left a inner
      have hl := low.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos b))
      omega
    _ ≤ (a+b+1)*((a+b+1)*(R*(4*p+10))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

theorem directRect (a : Rect V (Scalar I K)) (u v : V → Scalar I K)
    (hu : ∀ x, Can ∅ 0 (u x)) (hv : ∀ y, Can ∅ 0 (v y))
    (hr : 1 ≤ R) (hl : a.length ≤ p) (hw : ∀ w ∈ a, w.length ≤ R ∧ Priced s t c w) :
    Can ∅ (((∑ x ∈ s, c x)+(∑ y ∈ t, c y))*(p*R) +
      (s.card+t.card+1)*((s.card+t.card+1)*R)*(4*p+10))
      (∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y) := by
  obtain ⟨W,hW,he⟩ := directStock a hl hw
  have hp (x : V) (hx : x ∈ s) (y : V) (hy : y ∈ t) :
      Can (∅ ∪ W) (3+p*(2*R+2)) (u x * v y * point a x y) := by
    have hi : Can (∅ ∪ W) 0 (u x) := (hu x).mono (empty_subset _) le_rfl
    have hj : Can (∅ ∪ W) 0 (v y) := (hv y).mono (empty_subset _) le_rfl
    exact ((hi.mul hj).mul (he x hx y hy)).raise (by omega)
  have hc := total s (fun x => ∑ y ∈ t, u x * v y * point a x y)
    (fun x hx => total t (fun y => u x * v y * point a x y) (hp x hx))
  exact (hc.release hW).raise (Nat.add_le_add_left (directLimit s.card t.card p hr) _)

theorem expandedLimit (base S p : ℕ) (hr : 1 ≤ R) :
    base + S*(R^p*(p+3)) + 4*R^p + 1 ≤ base + (S+1)*R^p*(4*p+10) := by
  have h : 1 ≤ R^p := one_le_pow₀ hr
  calc
    _ ≤ base + (S*R^p*(p+3) + R^p*5) := by rw [← mul_assoc]; omega
    _ ≤ base + (S*R^p*(4*p+10) + R^p*(4*p+10)) := Nat.add_le_add_left
      (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))) _
    _ = _ := by ring

theorem hybrid (a : Rect V (Scalar I K)) (u v : V → Scalar I K)
    (hu : ∀ x, Can ∅ 0 (u x)) (hv : ∀ y, Can ∅ 0 (v y))
    (hr : 1 ≤ R) (hl : a.length ≤ p) (hw : ∀ w ∈ a, w.length ≤ R ∧ Priced s t c w) :
    Can ∅ (hybridCost s t c p R) (∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y) := by
  unfold hybridCost volume
  rcases le_total (R^p) ((s.card+t.card+1)*R) with h | h
  · rw [min_eq_left h]
    refine (expand a u v hu hv hr hl hw).raise ?_
    unfold crossCost
    exact expandedLimit _ _ p hr
  · rw [min_eq_right h]
    exact directRect a u v hu hv hr hl hw

end DyadicRank.StoredCut

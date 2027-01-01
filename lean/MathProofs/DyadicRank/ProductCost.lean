import MathProofs.DyadicRank.Product
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr

/-! Width and scalar ring operations for stored products. Flat arrays on
the shores are shared. Concatenation, slicing and transpose only reindex
terms. These counts exclude allocation, routing and memory access. -/
noncomputable section
namespace DyadicRank.Hier
variable {V K : Type} [CommRing K] [DecidableEq V]

omit [DecidableEq V] in
private theorem update_fits (r : ℕ) (d : ℕ) (a : Store V K d) (u : Strip V K)
    (h : Fits r d a) : Fits (r + u.length) d (update d a u) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    obtain ⟨hx,hy,hl,hr⟩ := h
    simp only [update, Fits, List.length_append]
    exact ⟨Nat.add_le_add_right hx _, Nat.add_le_add_right hy _, ih _ hl, ih _ hr⟩

omit [CommRing K] [DecidableEq V] in
theorem weaken {r q d : ℕ} {a : Store V K d} (h : Fits r d a) (he : r ≤ q) :
    Fits q d a := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨h.1.trans he, h.2.1.trans he, ih h.2.2.1, ih h.2.2.2⟩

theorem product_mixed (p q d : ℕ) (vs : List V) (a b : Store V K d)
    (ha : Fits p d a) (hb : Fits q d b) : Fits (p+d*q) d (product d vs a b) := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    obtain ⟨ax,ay,al,ar⟩ := ha
    obtain ⟨bx,by',bl,br⟩ := hb
    simp only [product, Fits]
    refine ⟨?_,?_, weaken (update_fits _ _ _ _ (ih _ _ _ al bl)) ?_,
      weaken (update_fits _ _ _ _ (ih _ _ _ ar br)) ?_⟩
    all_goals simp only [off, corr, send, rev, List.length_append, List.length_map, Nat.succ_mul]
    all_goals omega

theorem product_width (r d : ℕ) (vs : List V) (a b : Store V K d)
    (ha : Fits r d a) (hb : Fits r d b) : Fits ((d+1)*r) d (product d vs a b) := by
  rw [Nat.succ_mul, add_comm]
  exact product_mixed _ _ _ _ _ _ ha hb

/-- The dense dot products at a leaf include the addition to an accumulator.
Each term above the leaves projects once and scatters once. -/
def mvCost : (d : ℕ) → List V → Store V K d → ℕ
  | 0, vs, _ => 2 * vs.length * vs.length
  | d+1, vs, a =>
    mvCost d (left vs) a.ll + mvCost d (right vs) a.rr +
    vs.length * (2 * (a.lr.length + a.rl.length) + 1)

omit [DecidableEq V] [CommRing K] in
theorem flip_cost (d : ℕ) (vs : List V) (a : Store V K d) :
    mvCost d vs (flip d a) = mvCost d vs a := by
  induction d generalizing vs with
  | zero => rfl
  | succ d ih =>
    simp only [mvCost, flip, rev, List.length_map, ih]
    rw [add_comm a.rl.length a.lr.length]

def vectorRate (d r : ℕ) := 2 + d * (4*r+1)

omit [DecidableEq V] [CommRing K] in
theorem mvCost_le (r d : ℕ) (vs : List V) (a : Store V K d) (ha : Fits r d a)
    (hd : vs.length ≤ 2^d) : mvCost d vs a ≤ vs.length * vectorRate d r := by
  induction d generalizing vs with
  | zero =>
    rw [pow_zero] at hd
    simp only [mvCost, vectorRate, Nat.zero_mul, Nat.add_zero]
    nlinarith
  | succ d ih =>
    obtain ⟨hx,hy,hl,hr⟩ := ha
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2 ^ d := by simp only [left, List.length_take]; omega
    have h₂ : (right vs).length ≤ 2 ^ d := by simp only [right, List.length_drop]; omega
    rw [mvCost]
    refine (Nat.add_le_add (Nat.add_le_add (ih _ _ hl h₁) (ih _ _ hr h₂))
      (Nat.mul_le_mul_left vs.length (show 2*(a.lr.length+a.rl.length)+1 ≤ 4*r+1 by omega))).trans_eq ?_
    rw [← add_mul, ← List.length_append, join]
    unfold vectorRate
    ring

/-- Each off-diagonal product applies two child hierarchies, one
transposed. The transpose has the same application cost. -/
def offCost (d : ℕ) (l r : List V) (a b : Store V K d) (u v : Strip V K) :=
  v.length * mvCost d l a + u.length * mvCost d r b

/-- Apply the first strip to each column of the second one. The update
visits every target leaf once, spending two operations per term there. -/
def corrCost (l r : List V) (u v : Strip V K) :=
  2 * (l.length+r.length) * u.length * v.length + 2 * l.length * v.length

def mulCost : (d : ℕ) → List V → Store V K d → Store V K d → ℕ
  | 0, vs, _, _ => 2 * vs.length * vs.length * vs.length
  | d+1, vs, a, b =>
    let l := left vs
    let r := right vs
    mulCost d l a.ll b.ll + mulCost d r a.rr b.rr +
    (offCost d l r a.ll b.rr a.lr b.lr + offCost d r l a.rr b.ll a.rl b.rl +
      corrCost l r a.lr b.rl + corrCost r l a.rl b.lr)

def levelRate (d r : ℕ) := 2*r*vectorRate d r + 4*r*r + 2*r

def productRate (d r : ℕ) := 2 + d * levelRate d r

omit [DecidableEq V] [CommRing K] in
private theorem off_le (r d : ℕ) (l t : List V) (a b : Store V K d) (u v : Strip V K)
    (ha : Fits r d a) (hb : Fits r d b) (hu : u.length ≤ r) (hv : v.length ≤ r)
    (hl : l.length ≤ 2^d) (ht : t.length ≤ 2^d) :
    offCost d l t a b u v ≤ r * (l.length * vectorRate d r) + r * (t.length * vectorRate d r) :=
  Nat.add_le_add (Nat.mul_le_mul hv (mvCost_le _ _ _ _ ha hl))
    (Nat.mul_le_mul hu (mvCost_le _ _ _ _ hb ht))

omit [DecidableEq V] [CommRing K] in
private theorem corr_le (r : ℕ) (l t : List V) (u v : Strip V K)
    (hu : u.length ≤ r) (hv : v.length ≤ r) :
    corrCost l t u v ≤ 2 * (l.length+t.length) * r * r + 2 * l.length * r := by
  unfold corrCost
  gcongr

omit [DecidableEq V] [CommRing K] in
theorem mulCost_le (r d : ℕ) (vs : List V) (a b : Store V K d)
    (ha : Fits r d a) (hb : Fits r d b) (hd : vs.length ≤ 2^d) :
    mulCost d vs a b ≤ vs.length * productRate d r := by
  induction d generalizing vs with
  | zero =>
    rw [pow_zero] at hd
    interval_cases h : vs.length <;> simp [mulCost, productRate, h]
  | succ d ih =>
    obtain ⟨ax,ay,al,ar⟩ := ha
    obtain ⟨bx,by',bl,br⟩ := hb
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2 ^ d := by simp only [left, List.length_take]; omega
    have h₂ : (right vs).length ≤ 2 ^ d := by simp only [right, List.length_drop]; omega
    have ht : levelRate d r ≤ levelRate (d+1) r := by unfold levelRate vectorRate; gcongr; omega
    simp only [mulCost]
    refine (Nat.add_le_add (Nat.add_le_add (ih _ _ _ al bl h₁) (ih _ _ _ ar br h₂))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (off_le _ _ _ _ _ _ _ _ al br ax bx h₁ h₂)
        (off_le _ _ _ _ _ _ _ _ ar bl ay by' h₂ h₁))
        (corr_le _ _ _ _ _ ax by')) (corr_le _ _ _ _ _ ay bx))).trans ?_
    have he : (left vs).length + (right vs).length = vs.length := by
      rw [← List.length_append, join]
    calc
      _ = vs.length * (2 + (d+1) * levelRate d r) := by
        rw [← he]
        unfold productRate levelRate
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)

/-- Joint guarantee for the same generated product over the entire order. -/
theorem build_product [Fintype V] (o : Order V) (A B : Kernel V K) (r : ℕ)
    (a b : Store V K (depth o))
    (ha : Holds A (depth o) o.vertices a) (hb : Holds B (depth o) o.vertices b)
    (fa : Fits r (depth o) a) (fb : Fits r (depth o) b) :
    let c := product (depth o) o.vertices a b
    Holds (fun i j => ∑ k, A i k * B k j) (depth o) o.vertices c ∧
    Fits ((depth o + 1)*r) (depth o) c ∧
    mulCost (depth o) o.vertices a b ≤ o.vertices.length * productRate (depth o) r := by
  refine ⟨?_, product_width r _ _ _ _ fa fb,
    mulCost_le r _ _ _ _ fa fb (Nat.le_pow_clog (by decide) _)⟩
  have h := product_ok A B _ _ _ _ o.nodup ha hb
  rw [o.covers] at h
  exact h

end DyadicRank.Hier

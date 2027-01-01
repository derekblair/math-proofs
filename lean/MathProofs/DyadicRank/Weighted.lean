import MathProofs.DyadicRank.FromLists

/-! Paths with vertex weights. Write the product in transposed order so
the correction at every depth has the original adjacency width. The
structure and dimensions of all operations are independent of weights. -/
noncomputable section
namespace DyadicRank.Hier
open Finset

variable {V K : Type} [CommRing K]

def scale (w : V → K) : (d : ℕ) → Store V K d → Store V K d
  | 0, a => fun i j => w i * a i j
  | d+1, a =>
    ⟨scale w d a.ll, scale w d a.rr, send (w * ·) a.lr, send (w * ·) a.rl⟩

omit [CommRing K] in
theorem flip_fits {r d : ℕ} {a : Store V K d} (h : Fits r d a) : Fits r d (flip d a) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    simp only [flip, Fits, rev, List.length_map]
    exact ⟨h.2.1,h.1,ih h.2.2.1,ih h.2.2.2⟩

theorem scale_fits (w : V → K) {r d : ℕ} {a : Store V K d} (h : Fits r d a) :
    Fits r d (scale w d a) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    simp only [scale, Fits, send, List.length_map]
    exact ⟨h.1,h.2.1,ih h.2.2.1,ih h.2.2.2⟩

private theorem scale_entry (w : V → K) (a : Strip V K) (i j : V) :
    entry (send (w * ·) a) i j = w i * entry a i j := by
  induction a with
  | nil => simp [entry, send]
  | cons t a ih =>
    simp only [entry, send, List.map_cons, List.sum_cons, Pi.mul_apply, mul_add, mul_assoc] at *
    rw [ih]

def scaleCost : (d : ℕ) → List V → Store V K d → ℕ
  | 0, vs, _ => vs.length * vs.length
  | d+1, vs, a =>
    scaleCost d (left vs) a.ll + scaleCost d (right vs) a.rr +
    ((left vs).length * a.lr.length + (right vs).length * a.rl.length)

omit [CommRing K] in
theorem scaleCost_le (r d : ℕ) (vs : List V) (a : Store V K d) (h : Fits r d a)
    (hd : vs.length ≤ 2^d) : scaleCost d vs a ≤ vs.length * (1+d*r) := by
  induction d generalizing vs with
  | zero =>
    rw [pow_zero] at hd
    simpa [scaleCost] using Nat.mul_le_mul_left vs.length hd
  | succ d ih =>
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2 ^ d := by simp only [left, List.length_take]; omega
    have h₂ : (right vs).length ≤ 2 ^ d := by simp only [right, List.length_drop]; omega
    rw [scaleCost]
    refine (Nat.add_le_add (Nat.add_le_add (ih _ _ h.2.2.1 h₁) (ih _ _ h.2.2.2 h₂))
      (Nat.add_le_add (Nat.mul_le_mul_left _ h.1) (Nat.mul_le_mul_left _ h.2.1))).trans_eq ?_
    rw [← add_mul, ← add_mul, ← List.length_append, join]
    ring

variable [DecidableEq V]

theorem scale_ok (w : V → K) (A : Kernel V K) (d : ℕ) (vs : List V) (a : Store V K d)
    (h : Holds A d vs a) : Holds (fun i j => w i * A i j) d vs (scale w d a) := by
  induction d generalizing vs with
  | zero => exact fun i hi j hj => congrArg (w i * ·) (h i hi j hj)
  | succ d ih =>
    obtain ⟨hl,hr,hx,hy⟩ := h
    simp only [scale, Holds, scale_entry]
    exact ⟨ih _ _ hl, ih _ _ hr, fun i hi j hj => congrArg _ (hx i hi j hj),
      fun i hi j hj => congrArg _ (hy i hi j hj)⟩

variable [Fintype V]

def chain (o : Order V) (a : Store V K (depth o)) : List (V → K) → Store V K (depth o)
  | [] => flip (depth o) a
  | w :: ws =>
    product (depth o) o.vertices (chain o a ws) (scale w (depth o) (flip (depth o) a))

def stored (o : Order V) (a : Store V K (depth o)) (ws : List (V → K)) :=
  flip (depth o) (chain o a ws)

def chainCost (o : Order V) (a : Store V K (depth o)) : List (V → K) → ℕ
  | [] => 0
  | w :: ws =>
    chainCost o a ws + scaleCost (depth o) o.vertices (flip (depth o) a) +
      mulCost (depth o) o.vertices (chain o a ws) (scale w (depth o) (flip (depth o) a))

def width (d r k : ℕ) := r + k * (d*r)

theorem chain_fits (o : Order V) (a : Store V K (depth o)) (ws : List (V → K)) (r : ℕ)
    (h : Fits r (depth o) a) : Fits (width (depth o) r ws.length) (depth o) (chain o a ws) := by
  induction ws with
  | nil => simpa [chain, width] using flip_fits h
  | cons w ws ih =>
    rw [chain, List.length_cons, show width (depth o) r (ws.length+1) =
      width (depth o) r ws.length + depth o*r by unfold width; ring]
    exact product_mixed _ _ _ _ _ _ ih (scale_fits w (flip_fits h))

def kernel (A : Kernel V K) : List (V → K) → Kernel V K
  | [] => A
  | w :: ws => fun x y => ∑ i, (A x i * w i) * kernel A ws i y

theorem stored_kernel (o : Order V) (A : Kernel V K) (a : Store V K (depth o)) (ws : List (V → K))
    (ha : Holds A (depth o) o.vertices a) :
    Holds (kernel A ws) (depth o) o.vertices (stored o a ws) := by
  suffices h : Holds (fun x y => kernel A ws y x) (depth o) o.vertices (chain o a ws) from
    flip_ok _ _ _ _ h
  induction ws with
  | nil => exact flip_ok _ _ _ _ ha
  | cons w ws ih =>
    rw [chain]
    refine congr_ok _ _ _ (product_ok _ _ _ _ _ _ o.nodup ih
      (scale_ok w _ _ _ _ (flip_ok _ _ _ _ ha))) ?_
    intro x _ y _
    rw [combine, o.covers, kernel]
    exact sum_congr rfl fun i _ => by ring

theorem stored_ok (o : Order V) (A : Mat V) (a : Store V ℚ (depth o)) (ws : List (V → ℚ))
    (ha : Holds A (depth o) o.vertices a) :
    Holds (path A ws) (depth o) o.vertices (stored o a ws) := by
  have e : kernel (fun x y => A x y) ws = (fun x y => path A ws x y) := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      funext x y
      rw [kernel, ih, path_step]
  change Holds (fun x y => path A ws x y) _ _ _
  rw [← e]
  exact stored_kernel o _ a ws ha

def pathRate (d r R : ℕ) := 1+d*r+productRate d R

theorem chainCost_le (o : Order V) (a : Store V K (depth o)) (ws : List (V → K)) (r R : ℕ)
    (h : Fits r (depth o) a) (hr : width (depth o) r ws.length ≤ R) :
    chainCost o a ws ≤ ws.length * o.vertices.length * pathRate (depth o) r R := by
  have hd : o.vertices.length ≤ 2 ^ depth o := Nat.le_pow_clog (by decide) _
  induction ws with
  | nil => simp [chainCost]
  | cons w ws ih =>
    have hm : width (depth o) r ws.length ≤ R := by
      refine le_trans ?_ hr
      unfold width
      gcongr
      simp
    have hl : r ≤ R := le_trans (Nat.le_add_right _ _) hm
    rw [chainCost]
    refine (Nat.add_le_add (Nat.add_le_add (ih hm) (scaleCost_le r _ _ _ (flip_fits h) hd))
      (mulCost_le R _ _ _ _ (weaken (chain_fits o a ws r h) hm)
        (scale_fits w (flip_fits (weaken h hl))) hd)).trans_eq ?_
    rw [List.length_cons]
    unfold pathRate
    ring

theorem raw_path (o : Order V) (N : V → List V) (ws : List (V → ℚ)) (r : ℕ)
    (h : bounded (Sparse.host N) r (depth o) o.vertices) :
    let a := Sparse.build N (depth o) o.vertices
    let R := width (depth o) r ws.length
    Holds (path (Sparse.host N) ws) (depth o) o.vertices (stored o a ws) ∧
    Fits R (depth o) (stored o a ws) ∧
    chainCost o a ws ≤ ws.length * o.vertices.length * pathRate (depth o) r R :=
  ⟨stored_ok _ _ _ _ (Sparse.build_ok _ _ _),
   flip_fits (chain_fits _ _ _ _ (Sparse.build_fits _ _ _ _ h)),
   chainCost_le _ _ _ _ _ (Sparse.build_fits _ _ _ _ h) le_rfl⟩

end DyadicRank.Hier

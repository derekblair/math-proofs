import MathProofs.DyadicRank.Layout

/-! A reusable hierarchy of rank-one updates, flattened in postorder.
Project the input on a source shore once, then scatter the scalar on the
target shore. Count one multiplication and one addition per incidence. -/
noncomputable section
namespace DyadicRank
open Finset

structure Patch (V : Type) where
  dst : Finset V
  src : Finset V
  u : V → ℚ
  v : V → ℚ

namespace Patch
variable {V : Type} [DecidableEq V]

def applyOne (b : Patch V) (z : V → ℚ) : V → ℚ :=
  let coeff := ∑ y ∈ b.src, b.v y * z y
  fun x => if x ∈ b.dst then b.u x * coeff else 0

def applyAll (bs : List (Patch V)) (z : V → ℚ) (x : V) :=
  (bs.map fun b => applyOne b z x).sum

def work (bs : List (Patch V)) := (bs.map fun b => 2 * (b.dst.card + b.src.card)).sum

def emit (s t : Finset V) (ts : List (Term V)) : List (Patch V) :=
  ts.map fun q => ⟨s,t,q.1,q.2⟩

omit [DecidableEq V] in
theorem emit_work (s t : Finset V) (ts : List (Term V)) :
    work (emit s t ts) = 2 * (s.card + t.card) * ts.length := by
  induction ts with
  | nil => simp [work, emit]
  | cons q ts ih =>
    simp only [emit, work, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [ih, Nat.mul_succ, add_comm]

theorem emit_spec (s t : Finset V) (ts : List (Term V)) (z : V → ℚ) (x : V) :
    applyAll (emit s t ts) z x =
      if x ∈ s then ∑ y ∈ t, decode ts x y * z y else 0 := by
  induction ts with
  | nil => simp [emit, applyAll, decode]
  | cons q ts ih =>
    simp only [emit, applyAll, List.map_cons, List.sum_cons] at *
    rw [ih]
    by_cases hx : x ∈ s
    · simp [applyOne, hx, decode, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    · simp [applyOne, hx]

theorem apply_append (l r : List (Patch V)) (z : V → ℚ) (x : V) :
    applyAll (l ++ r) z x = applyAll l z x + applyAll r z x := by
  simp [applyAll]

omit [DecidableEq V] in
theorem work_append (l r : List (Patch V)) : work (l ++ r) = work l + work r := by
  simp [work]

def leaves (A : Mat V) (vs : List V) : List (Patch V) :=
  vs.map fun x => ⟨{x},{x},fun _ => A x x, fun _ => 1⟩

omit [DecidableEq V] in
private theorem leaves_work (A : Mat V) (vs : List V) :
    work (leaves A vs) = 4 * vs.length := by
  induction vs with
  | nil => simp [work, leaves]
  | cons a vs ih =>
    simp only [leaves, work, List.map_cons, List.sum_cons, List.length_cons, card_singleton] at *
    rw [ih]
    omega

private theorem leaves_eq (A : Mat V) (vs : List V)
    (hd : vs.length ≤ 1) (z : V → ℚ) (x : V) :
    applyAll (leaves A vs) z x =
      if x ∈ vs.toFinset then ∑ y ∈ vs.toFinset, A x y * z y else 0 := by
  cases vs with
  | nil => simp [applyAll, leaves]
  | cons a vs =>
    have he : vs = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hd; omega)
    subst vs
    by_cases ha : x = a <;> simp [applyAll, leaves, applyOne, ha]

variable [Fintype V]

def cross (o : Order V) (A : Mat V) (s t : Finset V) :=
  emit s t (recover o (cut A s t))

private theorem cross_spec (o : Order V) (A : Mat V) (s t : Finset V) (z : V → ℚ) (x : V) :
    applyAll (cross o A s t) z x = if x ∈ s then ∑ y ∈ t, A x y * z y else 0 := by
  rw [cross, emit_spec]
  split
  next hx =>
    apply sum_congr rfl
    intro y hy
    rw [(recover_spec _ _).2, cut_apply A hx hy]
  next => rfl

def build (o : Order V) (A : Mat V) : ℕ → List V → List (Patch V)
  | 0, vs => leaves A vs
  | d+1, vs => if vs.length ≤ 1 then leaves A vs else
    let l := left vs
    let r := right vs
    build o A d l ++ build o A d r ++ cross o A l.toFinset r.toFinset ++
      cross o A r.toFinset l.toFinset

private theorem build_eq (o : Order V) (A : Mat V) (d : ℕ) (vs : List V)
    (h : vs.Nodup) (hd : vs.length ≤ 2^d) (z : V → ℚ) (x : V) :
    applyAll (build o A d vs) z x =
      if x ∈ vs.toFinset then ∑ y ∈ vs.toFinset, A x y * z y else 0 := by
  induction d generalizing vs with
  | zero => exact leaves_eq A vs (by simpa using hd) z x
  | succ d ih =>
    rw [build]
    split
    · exact leaves_eq _ _ (by assumption) _ _
    obtain ⟨hl, hr, hj⟩ := shores h
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2 ^ d := by simp only [left, List.length_take]; omega
    have h₂ : (right vs).length ≤ 2 ^ d := by simp only [right, List.length_drop]; omega
    have hu : vs.toFinset = (left vs).toFinset ∪ (right vs).toFinset := by
      rw [← List.toFinset_append, join]
    simp only [apply_append, ih _ hl h₁, ih _ hr h₂, cross_spec, hu, mem_union, sum_union hj]
    by_cases hx : x ∈ (left vs).toFinset
    · simp [hx, disjoint_left.mp hj hx]
    · by_cases hy : x ∈ (right vs).toFinset <;> simp [hx, hy, add_comm]

private theorem build_work (o : Order V) (A : Mat V) (r d : ℕ) (vs : List V)
    (h : bounded A r d vs) : work (build o A d vs) ≤ 4 * vs.length * (1 + d * r) := by
  induction d generalizing vs with
  | zero => simp [build, leaves_work]
  | succ d ih =>
    rw [build]
    split
    · rw [leaves_work]
      exact Nat.le_mul_of_pos_right _ (by omega)
    next hs =>
      obtain ⟨ha,hb,hl,hr⟩ := h (by omega)
      have hu : (left vs).length + (right vs).length = vs.length := by
        rw [← List.length_append, join]
      have hlen : (left vs).toFinset.card + (right vs).toFinset.card ≤ vs.length :=
        (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)).trans_eq hu
      simp only [work_append, cross, emit_work, (recover_spec o _).1]
      have hrev := hlen
      rw [add_comm] at hrev
      refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ih _ hl) (ih _ hr))
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hlen) ha))
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hrev) hb)).trans_eq ?_
      rw [← hu]
      ring

theorem apply_bound (o : Order V) (A : Mat V) (r : ℕ)
    (h : bounded A r (depth o) o.vertices) :
    let bs := build o A (depth o) o.vertices
    (∀ z x, applyAll bs z x = ∑ y, A x y * z y) ∧
      work bs ≤ 4 * o.vertices.length * (1 + depth o * r) := by
  refine ⟨?_, build_work o A r _ _ h⟩
  intro z x
  simpa only [o.covers, mem_univ, ite_true] using
    build_eq o A (depth o) o.vertices o.nodup (Nat.le_pow_clog (by decide) _) z x

/-- A path can leave and re-enter a sibling interval. The rank bound
used here includes those paths. Setup of the path hierarchy is separate. -/
theorem path_apply (o : Order V) (A : Mat V) (r : ℕ)
    (h : bounded A r (depth o) o.vertices) (ws : List (V → ℚ)) :
    let bs := build o (path A ws) (depth o) o.vertices
    (∀ z x, applyAll bs z x = ∑ y, path A ws x y * z y) ∧
      work bs ≤ 4 * o.vertices.length *
        (1 + depth o * ((ws.length + 1) * (depth o * r))) :=
  apply_bound o (path A ws) _ (path_width A ws o r h)

end Patch
end DyadicRank

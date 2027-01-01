import MathProofs.DyadicRank.Sparse
import MathProofs.DyadicRank.Layout
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! Balanced recursion on the original row IDs. The recorded batches
are exactly the inputs to the Gram merges. Charge support membership
probes and one d^w algebra charge per modular elimination at dimension d.
The two parts of the charge, the membership tests and the eliminations, are
bounded separately by the two terms of the allowance. -/
noncomputable section
namespace DyadicRank.Sparse
open Finset Matrix
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]

structure Plan (I : Type) where
  ids : Finset I
  batches : List (Finset I)

def tree (R : I → Finset J) : ℕ → List I → Plan I
  | 0, vs => ⟨keep R vs.toFinset, [vs.toFinset]⟩
  | d+1, vs =>
    let a := tree R d (left vs)
    let b := tree R d (right vs)
    let t := a.ids ∪ b.ids
    ⟨keep R t, t :: (a.batches ++ b.batches)⟩

theorem partition (vs : List I) :
    (left vs).toFinset ∪ (right vs).toFinset = vs.toFinset := by
  rw [← List.toFinset_append, join]

theorem tree_basis (R : I → Finset J) (d : ℕ) (vs : List I) :
    BasisFor R vs.toFinset (tree R d vs).ids := by
  induction d generalizing vs with
  | zero => exact keep_spec _ _
  | succ d ih =>
    have h := merge (ih (left vs)) (ih (right vs))
    rw [partition] at h
    exact h

def mass (R : I → Finset J) (s : Finset I) := ∑ i ∈ s, (R i).card

def rounds (d W : ℕ) := (moduli 1 (Gram.cap d W)).length

def logs (n W : ℕ) := Nat.clog 2 n + Nat.clog 2 W + 2

theorem rounds_le {d n W : ℕ} (hd : d ≤ n) (hp : 0 < d) :
    rounds d W ≤ d * logs n W := by
  rw [rounds, (moduli_spec 1 _ Nat.one_pos).1]
  have hb := (Nat.le_pow_clog (by decide : 1 < 2) (Gram.cap d W)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Gram.cap_bits d W))
  have he : (Nat.clog 2 d + Nat.clog 2 W) * d + 2 ≤ d * logs n W := by
    have hm := Nat.clog_mono_right 2 hd
    unfold logs
    nlinarith
  apply Nat.clog_le_of_le_pow
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [pow_add]
  have h : 0 < 2 ^ ((Nat.clog 2 d + Nat.clog 2 W) * d) := by positivity
  omega

def probes (R : I → Finset J) (s : Finset I) : ℕ := s.card * mass R s

/-- The membership tests of all batches of a plan. -/
def tests (R : I → Finset J) (p : Plan I) : ℕ := (p.batches.map (probes R)).sum

/-- The elimination charge of one batch, without its support probes. -/
def elim (J : Type) [Fintype J] (w : ℝ) {I : Type} (s : Finset I) : ℝ :=
  rounds s.card (limit J) * (s.card : ℝ) ^ w

def charge (R : I → Finset J) (w : ℝ) (s : Finset I) : ℝ :=
  probes R s + rounds s.card (limit J) * (s.card : ℝ) ^ w

omit [DecidableEq I] [DecidableEq J] in
theorem charge_eq (R : I → Finset J) (w : ℝ) (s : Finset I) :
    charge R w s = (probes R s : ℝ) + elim J w s := rfl

def bill (R : I → Finset J) (w : ℝ) (p : Plan I) :=
  (p.batches.map (charge R w)).sum

/-- The eliminations of all batches of a plan. -/
def elimBill (J : Type) [Fintype J] (w : ℝ) {I : Type} (p : Plan I) : ℝ :=
  (p.batches.map (elim J w)).sum

omit [DecidableEq I] [DecidableEq J] in
theorem elim_nonneg (J : Type) [Fintype J] (w : ℝ) {I : Type} (s : Finset I) :
    0 ≤ elim J w s := by
  unfold elim
  positivity

omit [DecidableEq I] [DecidableEq J] in
theorem elimBill_nonneg (J : Type) [Fintype J] (w : ℝ) {I : Type} (p : Plan I) :
    0 ≤ elimBill J w p :=
  List.sum_nonneg fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact elim_nonneg J w s

omit [DecidableEq I] [DecidableEq J] in
theorem bill_eq (R : I → Finset J) (w : ℝ) (p : Plan I) :
    bill R w p = (tests R p : ℝ) + elimBill J w p := by
  unfold bill tests elimBill
  induction p.batches with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, charge_eq]
    rw [Nat.cast_add, ih]
    ring

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem probes_le (R : I → Finset J) {r : ℕ} {s t : Finset I}
    (hs : t ⊆ s) (ht : t.card ≤ 2*r) : probes R t ≤ 2 * r * mass R s := by
  have hm : mass R t ≤ mass R s :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  have hc := card_le_card hs
  unfold probes
  calc t.card * mass R t ≤ 2*r * mass R t := Nat.mul_le_mul_right _ ht
    _ ≤ 2*r * mass R s := Nat.mul_le_mul_left _ hm

def allowance (R : I → Finset J) (n r : ℕ) (w : ℝ) (s : Finset I) : ℝ :=
  (2 * (r : ℝ)) * mass R s + s.card * (logs n (limit J) : ℝ) * (2 * (r : ℝ)) ^ w

omit [DecidableEq I] [DecidableEq J] in
/-- The eliminations of a batch of at most `2r` rows cost at most the second
term of the allowance of a superset. -/
theorem elim_le (J : Type) [Fintype J] (n r : ℕ) (w : ℝ) (hw : 0 < w)
    {I : Type} {s t : Finset I} (hs : t ⊆ s) (hn : s.card ≤ n) (ht : t.card ≤ 2*r) :
    elim J w t ≤ (s.card : ℝ) * logs n (limit J) * (2 * (r:ℝ))^w := by
  have hc := card_le_card hs
  have hu : (t.card : ℝ) ≤ 2 * r := by exact_mod_cast ht
  unfold elim
  by_cases hz : t.card = 0
  · rw [hz, Nat.cast_zero, Real.zero_rpow hw.ne', mul_zero]
    positivity
  have hh := rounds_le (W := limit J) (hc.trans hn) (Nat.pos_of_ne_zero hz)
  have ha : (rounds t.card (limit J) : ℝ) ≤ (s.card : ℝ) * logs n (limit J) := by
    exact_mod_cast hh.trans (Nat.mul_le_mul_right _ hc)
  exact mul_le_mul ha (Real.rpow_le_rpow (by positivity) hu hw.le) (by positivity) (by positivity)

omit [DecidableEq I] [DecidableEq J] in
private theorem one_le (R : I → Finset J) (n r : ℕ) (w : ℝ) (hw : 0 < w)
    {s t : Finset I} (hs : t ⊆ s) (hn : s.card ≤ n) (ht : t.card ≤ 2*r) :
    charge R w t ≤ allowance R n r w s := by
  have h1 : (probes R t : ℝ) ≤ (2 * (r:ℝ)) * (mass R s : ℝ) := by
    exact_mod_cast probes_le R hs ht
  have h2 := elim_le J n r w hw hs hn ht
  unfold charge allowance
  unfold elim at h2
  linarith

omit [DecidableEq J] [Fintype J] in
private theorem split_mass (R : I → Finset J) (r : ℕ) {vs : List I} (h : vs.Nodup) :
    (2 * (r:ℝ)) * (mass R (left vs).toFinset : ℝ) + (2 * (r:ℝ)) * (mass R (right vs).toFinset : ℝ) =
      (2 * (r:ℝ)) * (mass R vs.toFinset : ℝ) := by
  obtain ⟨_,_,hj⟩ := shores h
  unfold mass
  rw [← partition vs, sum_union hj]
  push_cast
  ring

omit [DecidableEq J] in
private theorem split_bill (R : I → Finset J) (n r : ℕ) (w : ℝ) {vs : List I} (h : vs.Nodup) :
    allowance R n r w (left vs).toFinset + allowance R n r w (right vs).toFinset =
      allowance R n r w vs.toFinset := by
  have hj := (shores h).2.2
  unfold allowance mass
  rw [← partition vs, sum_union hj, card_union_of_disjoint hj, Nat.cast_add, Nat.cast_add]
  ring

omit [DecidableEq J] in
private theorem split_elim (n r : ℕ) (w : ℝ) {vs : List I} (h : vs.Nodup) :
    (((left vs).toFinset.card : ℝ) * logs n (limit J) * (2 * (r:ℝ))^w +
      ((right vs).toFinset.card : ℝ) * logs n (limit J) * (2 * (r:ℝ))^w) =
      (vs.toFinset.card : ℝ) * logs n (limit J) * (2 * (r:ℝ))^w := by
  obtain ⟨_,_,hj⟩ := shores h
  rw [← partition vs, card_union_of_disjoint hj, Nat.cast_add]
  ring

variable [Fintype I]

omit [Fintype I] in
private theorem ids_le (R : I → Finset J) {r : ℕ} (hr : (data R).rank ≤ r)
    (d : ℕ) (vs : List I) : (tree R d vs).ids.card ≤ r := by
  rw [(tree_basis R d vs).size]
  exact (rank_submatrix_le _ _ _).trans hr

omit [Fintype I] in
/-- A level pays for at most the original support mass once per candidate
column. The order length n, not the unknown rank, bounds logarithms. -/
theorem tree_bound (R : I → Finset J) (n r : ℕ) (w : ℝ) (hw : 0 < w)
    (hr : (data R).rank ≤ r) (hr' : 1 ≤ r) (d : ℕ) (vs : List I)
    (h : vs.Nodup) (hn : vs.length ≤ n) (hd : vs.length ≤ 2^d) :
    bill R w (tree R d vs) ≤ ((d : ℝ) + 1) * allowance R n r w vs.toFinset := by
  induction d generalizing vs with
  | zero =>
    have ht : vs.toFinset.card ≤ 2*r := vs.toFinset_card_le.trans (by rw [pow_zero] at hd; omega)
    simpa [bill,tree] using one_le R n r w hw (Subset.rfl) (vs.toFinset_card_le.trans hn) ht
  | succ d ih =>
    obtain ⟨hl,hu,_⟩ := shores h
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2 ^ d := by simp only [left, List.length_take]; omega
    have h₂ : (right vs).length ≤ 2 ^ d := by simp only [right, List.length_drop]; omega
    have he : (left vs).length + (right vs).length = vs.length := by
      rw [← List.length_append, join]
    have ha := ih (left vs) hl (by omega) h₁
    have hb := ih (right vs) hu (by omega) h₂
    let a := tree R d (left vs)
    let b := tree R d (right vs)
    have hs : a.ids ∪ b.ids ⊆ vs.toFinset :=
      (union_subset_union (tree_basis R d _).subset (tree_basis R d _).subset).trans
        (partition vs).subset
    have ht : (a.ids ∪ b.ids).card ≤ 2*r := by
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add (ids_le R hr _ _) (ids_le R hr _ _))
    have hc := one_le R n r w hw hs (vs.toFinset_card_le.trans hn) ht
    have heq := congrArg (fun t => ((d : ℝ)+1) * t) (split_bill R n r w h)
    simp only [bill, tree, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      Nat.cast_succ]
    unfold bill at ha hb
    unfold a b at hc
    linarith

omit [Fintype I] in
/-- The membership tests of all batches of a tree are at most `(d+1)` times
the first term of the allowance: the probe part of `tree_bound`. -/
theorem tree_tests (R : I → Finset J) (r : ℕ) (hr : (data R).rank ≤ r) (hr' : 1 ≤ r)
    (d : ℕ) (vs : List I) (h : vs.Nodup) (hd : vs.length ≤ 2^d) :
    (tests R (tree R d vs) : ℝ) ≤ ((d : ℝ) + 1) * ((2 * (r:ℝ)) * (mass R vs.toFinset : ℝ)) := by
  induction d generalizing vs with
  | zero =>
    have ht : vs.toFinset.card ≤ 2*r := vs.toFinset_card_le.trans (by rw [pow_zero] at hd; omega)
    simp only [tests, tree, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero,
      zero_add, Nat.cast_zero, one_mul]
    exact_mod_cast probes_le R (s := vs.toFinset) (t := vs.toFinset) Subset.rfl ht
  | succ d ih =>
    obtain ⟨hl,hu,_⟩ := shores h
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2 ^ d := by simp only [left, List.length_take]; omega
    have h₂ : (right vs).length ≤ 2 ^ d := by simp only [right, List.length_drop]; omega
    have ha := ih (left vs) hl h₁
    have hb := ih (right vs) hu h₂
    unfold tests at ha hb
    let a := tree R d (left vs)
    let b := tree R d (right vs)
    have hs : a.ids ∪ b.ids ⊆ vs.toFinset :=
      (union_subset_union (tree_basis R d _).subset (tree_basis R d _).subset).trans
        (partition vs).subset
    have ht : (a.ids ∪ b.ids).card ≤ 2*r := by
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add (ids_le R hr _ _) (ids_le R hr _ _))
    have hc : (probes R (a.ids ∪ b.ids) : ℝ) ≤ (2 * (r:ℝ)) * (mass R vs.toFinset : ℝ) := by
      exact_mod_cast probes_le R hs ht
    have heq := congrArg (fun t : ℝ => ((d : ℝ)+1) * t) (split_mass R r h)
    simp only [tests, tree, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      Nat.cast_add, Nat.cast_one]
    unfold a b at hc
    rw [show ((d:ℝ) + 1 + 1) = ((d:ℝ)+1) + 1 from rfl, add_mul, one_mul]
    linarith

omit [Fintype I] in
/-- The eliminations of all batches of a tree are at most `(d+1)` times the
second term of the allowance: the elimination part of `tree_bound`. -/
theorem tree_elim (R : I → Finset J) (n r : ℕ) (w : ℝ) (hw : 0 < w)
    (hr : (data R).rank ≤ r) (hr' : 1 ≤ r) (d : ℕ) (vs : List I)
    (h : vs.Nodup) (hn : vs.length ≤ n) (hd : vs.length ≤ 2^d) :
    elimBill J w (tree R d vs) ≤
      ((d : ℝ) + 1) * ((vs.toFinset.card : ℝ) * (logs n (limit J) : ℝ) * (2 * (r:ℝ))^w) := by
  induction d generalizing vs with
  | zero =>
    have ht : vs.toFinset.card ≤ 2*r := vs.toFinset_card_le.trans (by rw [pow_zero] at hd; omega)
    simp only [elimBill, tree, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero,
      zero_add, Nat.cast_zero, one_mul]
    exact elim_le J n r w hw (s := vs.toFinset) (t := vs.toFinset) (Subset.rfl)
      (vs.toFinset_card_le.trans hn) ht
  | succ d ih =>
    obtain ⟨hl,hu,_⟩ := shores h
    rw [pow_succ] at hd
    have h₁ : (left vs).length ≤ 2 ^ d := by simp only [left, List.length_take]; omega
    have h₂ : (right vs).length ≤ 2 ^ d := by simp only [right, List.length_drop]; omega
    have he : (left vs).length + (right vs).length = vs.length := by
      rw [← List.length_append, join]
    have ha := ih (left vs) hl (by omega) h₁
    have hb := ih (right vs) hu (by omega) h₂
    unfold elimBill at ha hb
    let a := tree R d (left vs)
    let b := tree R d (right vs)
    have hs : a.ids ∪ b.ids ⊆ vs.toFinset :=
      (union_subset_union (tree_basis R d _).subset (tree_basis R d _).subset).trans
        (partition vs).subset
    have ht : (a.ids ∪ b.ids).card ≤ 2*r := by
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add (ids_le R hr _ _) (ids_le R hr _ _))
    have hc := elim_le J n r w hw hs (vs.toFinset_card_le.trans hn) ht
    have heq := congrArg (fun t : ℝ => ((d : ℝ)+1) * t) (split_elim (J := J) (I := I) n r w h)
    simp only [elimBill, tree, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      Nat.cast_add, Nat.cast_one]
    unfold a b at hc
    rw [show ((d:ℝ) + 1 + 1) = ((d:ℝ)+1) + 1 from rfl, add_mul, one_mul]
    linarith

def plan (R : I → Finset J) (o : Order I) := tree R (depth o) o.vertices

/-- The membership tests of all batches of the plan. -/
theorem plan_tests (R : I → Finset J) (o : Order I) (r : ℕ)
    (hr : (data R).rank ≤ r) (hr' : 1 ≤ r) :
    (tests R (plan R o) : ℝ) ≤
      ((depth o : ℝ) + 1) * ((2 * (r:ℝ)) * (mass R univ : ℝ)) := by
  simpa only [o.covers, plan] using
    tree_tests R r hr hr' (depth o) o.vertices o.nodup (Nat.le_pow_clog (by decide) _)

/-- The eliminations of all batches of the plan. -/
theorem plan_elim (R : I → Finset J) (o : Order I) (r : ℕ) (w : ℝ) (hw : 0 < w)
    (hr : (data R).rank ≤ r) (hr' : 1 ≤ r) :
    elimBill J w (plan R o) ≤
      ((depth o : ℝ) + 1) * ((Fintype.card I : ℝ) * (logs o.vertices.length (limit J) : ℝ) *
        (2 * (r:ℝ))^w) := by
  simpa only [o.covers, plan, card_univ] using
    tree_elim R o.vertices.length r w hw hr hr' (depth o) o.vertices o.nodup le_rfl
      (Nat.le_pow_clog (by decide) _)

theorem plan_bound (R : I → Finset J) (o : Order I) (r : ℕ) (w : ℝ) (hw : 0 < w)
    (hr : (data R).rank ≤ r) (hr' : 1 ≤ r) :
    bill R w (plan R o) ≤ ((depth o : ℝ) + 1) * allowance R o.vertices.length r w univ := by
  simpa only [o.covers, plan] using tree_bound R o.vertices.length r w hw hr hr' (depth o)
    o.vertices o.nodup le_rfl (Nat.le_pow_clog (by decide) _)

end DyadicRank.Sparse

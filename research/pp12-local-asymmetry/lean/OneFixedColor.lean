import Std

namespace OneFixedColor

abbrev Vertex (m : Nat) := Fin m × Bool

/-- The two endpoint orderings on a cross edge are normalized by block index. -/
inductive Edge (m : Nat) where
  | vertical (i : Fin m)
  | cross (i j : Fin m) (h : i < j) (a b : Bool)
  deriving DecidableEq

variable {m : Nat}

def flip : Edge m → Edge m
  | .vertical i => .vertical i
  | .cross i j h a b => .cross i j h (!a) (!b)

def endpoints : Edge m → List (Vertex m)
  | .vertical i => [(i,false),(i,true)]
  | .cross i j _ a b => [(i,a),(j,b)]

def align : Edge m → Bool
  | .vertical _ => true
  | .cross _ _ _ a b => Bool.xor a b

def isVertical : Edge m → Bool
  | .vertical _ => true
  | .cross .. => false

def crossOne (e : Edge m) : Bool := !isVertical e && align e

def vertices (m : Nat) : List (Vertex m) :=
  (List.finRange m).flatMap (fun i => [(i,false),(i,true)])

def Perfect (P : List (Edge m)) : Prop :=
  (P.flatMap endpoints).Perm (vertices m)

def alignCount (P : List (Edge m)) : Nat := P.countP align

def ones (L : List (Vertex m)) : Nat := L.countP Prod.snd

private theorem count_block_ones (L : List (Fin m)) :
    ones (L.flatMap (fun i => [(i,false),(i,true)])) = L.length := by
  induction L with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.flatMap_cons, ones, List.countP_append, List.length_cons] at *
    rw [ih]
    change 1 + xs.length = xs.length + 1
    omega

theorem ones_vertices (m : Nat) : ones (vertices m) = m := by
  rw [vertices, count_block_ones, List.length_finRange]

private theorem binary (a b : Bool) :
    ((if a then 1 else 0) + (if b then 1 else 0)) % 2 =
      (if Bool.xor a b then 1 else 0) := by
  cases a <;> cases b <;> decide

private theorem edgeParity (e : Edge m) :
    ones (endpoints e) % 2 = (if align e then 1 else 0) := by
  cases e with
  | vertical i => rfl
  | cross i j h a b =>
    cases a <;> cases b <;> first | rfl | (change 2 % 2 = 0; decide)

theorem matching_align_parity (P : List (Edge m)) :
    alignCount P % 2 = ones (P.flatMap endpoints) % 2 := by
  induction P with
  | nil => rfl
  | cons e es ih =>
    simp only [alignCount, List.countP_cons, List.flatMap_cons, ones, List.countP_append] at *
    have he := edgeParity e
    change List.countP Prod.snd (endpoints e) % 2 = _ at he
    omega

theorem perfect_align_parity (P : List (Edge m)) (h : Perfect P) :
    alignCount P % 2 = m % 2 := by
  have hp := List.Perm.countP_eq Prod.snd h
  change ones (P.flatMap endpoints) = ones (vertices m) at hp
  rw [matching_align_parity, hp, ones_vertices]

theorem family_align_parity (A : List (List (Edge m))) (h : ∀ M ∈ A, Perfect M) :
    alignCount A.flatten % 2 = (m * A.length) % 2 := by
  induction A with
  | nil => simp [alignCount]
  | cons M Ms ih =>
    have hM := perfect_align_parity M (h M (by simp))
    have hs := ih (fun Q hQ => h Q (by simp [hQ]))
    simp only [alignCount, List.flatten_cons, List.countP_append, List.length_cons,
      Nat.mul_succ] at *
    omega

private theorem length_blocks (L : List (Fin m)) :
    (L.flatMap (fun i => ([(i,false),(i,true)] : List (Vertex m)))).length =
      2 * L.length := by
  induction L with
  | nil => rfl
  | cons i is ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *
    omega

private theorem length_ends (P : List (Edge m)) :
    (P.flatMap endpoints).length = 2 * P.length := by
  induction P with
  | nil => rfl
  | cons e es ih =>
    have he : (endpoints e).length = 2 := by cases e <;> rfl
    simp only [List.flatMap_cons, List.length_append, List.length_cons, he] at *
    omega

theorem perfect_length (P : List (Edge m)) (h : Perfect P) : P.length = m := by
  have hh := h.length_eq
  change (P.flatMap endpoints).length = (vertices m).length at hh
  rw [length_ends, vertices, length_blocks, List.length_finRange] at hh
  omega

#print axioms family_align_parity
#print axioms perfect_length


def verticalEdges (m : Nat) : List (Edge m) :=
  (List.finRange m).map Edge.vertical

def edgesBetween (i j : Fin m) : List (Edge m) :=
  if h : i < j then
    [.cross i j h false false, .cross i j h false true,
      .cross i j h true false, .cross i j h true true]
  else []

def crossEdges (m : Nat) : List (Edge m) :=
  (List.finRange m).flatMap (fun i => (List.finRange m).flatMap (edgesBetween i))

def allEdges (m : Nat) : List (Edge m) := verticalEdges m ++ crossEdges m

/-- Orbit-list encoding after identifying the fpf involution with bit flip.
The cover assertion is the actual one-factorization edge partition.
It does not prescribe what edges occur in the fixed matching. -/
structure OneFixed (m : Nat) where
  fixed : List (Edge m)
  chosen : List (List (Edge m))
  fixedPerfect : Perfect fixed
  chosenPerfect : ∀ P ∈ chosen, Perfect P
  pairCount : chosen.length = m - 1
  fixedInvariant : (fixed.map flip).Perm fixed
  cover : (fixed ++ (chosen.flatten ++ chosen.flatten.map flip)).Perm (allEdges m)

private theorem count_vert_mapped (i : Fin m) (L : List (Fin m)) :
    ((L.map Edge.vertical).count (Edge.vertical i)) = L.count i := by
  rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro j _
  simp [beq_iff_eq]

private theorem cross_ne_vertical (i : Fin m) {e : Edge m}
    (h : e ∈ crossEdges m) : e ≠ Edge.vertical i := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hj
  unfold edgesBetween at hk
  split at hk
  next hlt =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp
  next hlt => simp at hk

theorem vertical_count_all (i : Fin m) :
    (allEdges m).count (Edge.vertical i) = 1 := by
  rw [allEdges, List.count_append, verticalEdges, count_vert_mapped]
  have h1 : (List.finRange m).count i = 1 := by
    rw [(List.nodup_finRange m).count, ite_eq_left (List.mem_finRange i)]
  have h0 : (crossEdges m).count (Edge.vertical i) = 0 := by
    apply List.count_eq_zero.mpr
    intro h
    exact cross_ne_vertical i h rfl
  omega

private theorem flip_vert_count (i : Fin m) (es : List (Edge m)) :
    (es.map flip).count (Edge.vertical i) = es.count (Edge.vertical i) := by
  rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
  apply List.countP_congr
  intro e _
  cases e <;> simp [flip, beq_iff_eq]

theorem fixed_vertical_chosen_absent (z : OneFixed m) (i : Fin m) :
    z.fixed.count (Edge.vertical i) = 1 ∧ z.chosen.flatten.count (Edge.vertical i) = 0 := by
  have h := z.cover.count_eq (Edge.vertical i)
  rw [List.count_append, List.count_append, flip_vert_count, vertical_count_all] at h
  omega

private theorem vertical_filter_perm (z : OneFixed m) :
    (z.fixed.filter isVertical).Perm (verticalEdges m) := by
  apply List.perm_iff_count.mpr
  intro e
  cases e with
  | vertical i =>
    rw [List.count_filter (p := isVertical) (show isVertical (Edge.vertical i) = true from rfl),
      (fixed_vertical_chosen_absent z i).1, verticalEdges, count_vert_mapped]
    rw [(List.nodup_finRange m).count, ite_eq_left (List.mem_finRange i)]
  | cross i j h a b =>
    have hz : (z.fixed.filter isVertical).count (.cross i j h a b) = 0 := by
      apply List.count_eq_zero.mpr
      intro hh
      have hv := (List.mem_filter.mp hh).2
      simp [isVertical] at hv
    rw [hz]
    symm
    apply List.count_eq_zero.mpr
    intro hh
    obtain ⟨j, _, ej⟩ := List.mem_map.mp hh
    cases ej

theorem fixed_only_vertical (z : OneFixed m) :
    ∀ e ∈ z.fixed, isVertical e = true := by
  apply List.length_filter_eq_length_iff.mp
  have h := (vertical_filter_perm z).length_eq
  rw [verticalEdges, List.length_map, List.length_finRange] at h
  exact h.trans (perfect_length z.fixed z.fixedPerfect).symm

theorem chosen_only_cross (z : OneFixed m) :
    ∀ e ∈ z.chosen.flatten, isVertical e = false := by
  intro e he
  cases e with
  | vertical i =>
    exact False.elim (List.count_eq_zero.mp (fixed_vertical_chosen_absent z i).2 he)
  | cross i j h a b => rfl

private theorem flip_crossOne (e : Edge m) : crossOne (flip e) = crossOne e := by
  cases e with
  | vertical i => rfl
  | cross i j h a b => cases a <;> cases b <;> rfl

theorem double_chosen_crossOne (z : OneFixed m) :
    (allEdges m).countP crossOne = 2 * alignCount z.chosen.flatten := by
  have h := List.Perm.countP_eq crossOne z.cover
  have hfixed : z.fixed.countP crossOne = 0 := by
    apply List.countP_eq_zero.mpr
    intro e he
    simp [crossOne, fixed_only_vertical z e he]
  have flipCount : (z.chosen.flatten.map flip).countP crossOne =
      z.chosen.flatten.countP crossOne := by
    rw [List.countP_map]
    apply List.countP_congr
    intro e _
    rw [Function.comp_apply, flip_crossOne]
  have hc : z.chosen.flatten.countP crossOne = alignCount z.chosen.flatten := by
    apply List.countP_congr
    intro e he
    simp [crossOne, chosen_only_cross z e he]
  rw [List.countP_append, List.countP_append, hfixed, flipCount, hc] at h
  omega

private theorem consecutive_product_even (m : Nat) :
    (m * (m - 1)) % 2 = 0 := by
  by_cases h : m % 2 = 0
  · rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]
  · have k : (m - 1) % 2 = 0 := by omega
    rw [Nat.mul_mod, k, Nat.mul_zero]

theorem obstruction (z : OneFixed m) : (allEdges m).countP crossOne % 4 = 0 := by
  have h := family_align_parity z.chosen z.chosenPerfect
  rw [z.pairCount, consecutive_product_even] at h
  rw [double_chosen_crossOne z]
  omega


private def crossWeight (i j : Fin m) : Nat := if i < j then 2 else 0

private def weights (A B : List (Fin m)) : Nat :=
  ((A.map fun i => (B.map (crossWeight i)).sum)).sum

private theorem between_ones (i j : Fin m) :
    (edgesBetween i j).countP crossOne = crossWeight i j := by
  unfold edgesBetween crossWeight
  split <;> rfl

private theorem allEdges_eq_weights (m : Nat) :
    (allEdges m).countP crossOne = weights (List.finRange m) (List.finRange m) := by
  have zero : (verticalEdges m).countP crossOne = 0 := by
    apply List.countP_eq_zero.mpr
    intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    simp [crossOne, isVertical]
  rw [allEdges, List.countP_append, zero, Nat.zero_add]
  unfold crossEdges weights
  simp only [List.countP_flatMap, Function.comp_def, between_ones]

private theorem weights_right_cons_zero (A B : List (Fin (m + 1))) :
    weights A (0 :: B) = weights A B := by
  induction A with
  | nil => rfl
  | cons a as ih =>
    have hz : crossWeight a 0 = 0 := by simp [crossWeight, Fin.not_lt_zero]
    change (crossWeight a 0 + (B.map (crossWeight a)).sum) + weights as (0 :: B) =
      (B.map (crossWeight a)).sum + weights as B
    rw [hz, Nat.zero_add, ih]

private theorem weights_succ (A B : List (Fin m)) :
    weights (A.map Fin.succ) (B.map Fin.succ) = weights A B := by
  have hw (a b : Fin m) : crossWeight a.succ b.succ = crossWeight a b := by
    simp [crossWeight, Fin.succ_lt_succ_iff]
  simp [weights, List.map_map, Function.comp_def, hw]

private theorem zero_succ_weights (B : List (Fin m)) :
    ((B.map (fun j => crossWeight (0 : Fin (m + 1)) j.succ)).sum) = 2 * B.length := by
  induction B with
  | nil => rfl
  | cons j js ih =>
    have h : (0 : Fin (m+1)) < j.succ := by
      change 0 < j.val + 1
      omega
    simp [crossWeight, h] at *
    omega

private theorem weights_finRange_succ (m : Nat) :
    weights (List.finRange (m + 1)) (List.finRange (m + 1)) =
      2*m + weights (List.finRange m) (List.finRange m) := by
  rw [List.finRange_succ, weights_right_cons_zero]
  change ((((List.finRange m).map Fin.succ).map (crossWeight (0 : Fin (m+1)))).sum +
      weights ((List.finRange m).map Fin.succ) ((List.finRange m).map Fin.succ) = _)
  rw [List.map_map]
  change ((List.finRange m).map (fun j => crossWeight (0 : Fin (m+1)) j.succ)).sum +
      weights ((List.finRange m).map Fin.succ) ((List.finRange m).map Fin.succ) = _
  rw [zero_succ_weights, List.length_finRange, weights_succ]

theorem crossOne_count_all (m : Nat) :
    (allEdges m).countP crossOne = m * (m - 1) := by
  simp only [allEdges_eq_weights]
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [weights_finRange_succ, ih, Nat.succ_sub_one]
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.succ_sub_one]
      simp only [Nat.succ_mul, Nat.mul_succ]
      omega

#print axioms crossOne_count_all

theorem orderTwelve_crossOne_count : (allEdges 6).countP crossOne = 30 := by decide

theorem no_one_fixed_order_twelve (z : OneFixed 6) : False := by
  have h := obstruction z
  rw [orderTwelve_crossOne_count] at h
  omega

#print axioms vertical_count_all
#print axioms fixed_only_vertical
#print axioms double_chosen_crossOne
#print axioms obstruction
#print axioms orderTwelve_crossOne_count
#print axioms no_one_fixed_order_twelve


/-- The general obstruction in normalized block coordinates. -/
theorem blocks_product_mod_four (z : OneFixed m) : (m * (m - 1)) % 4 = 0 := by
  rw [← crossOne_count_all m]
  exact obstruction z

private theorem family_size (chosen : List (List (Edge m)))
    (h : ∀ P ∈ chosen, Perfect P) :
    chosen.flatten.length = m * chosen.length := by
  induction chosen with
  | nil => simp
  | cons P Ps ih =>
    have hP := perfect_length P (h P (by simp))
    have hPs := ih (fun Q hQ => h Q (by simp [hQ]))
    simp only [List.flatten_cons, List.length_append, List.length_cons, hP, hPs, Nat.mul_succ]
    omega

/-- At twelve vertices the size of the orbit list follows already from the
literal partition and perfectness; it need not be an input premise. -/
theorem no_one_fixed_order_twelve_of_partition
    (fixed : List (Edge 6)) (chosen : List (List (Edge 6)))
    (hf : Perfect fixed) (hp : ∀ P ∈ chosen, Perfect P)
    (hinv : (fixed.map flip).Perm fixed)
    (hc : (fixed ++ (chosen.flatten ++ chosen.flatten.map flip)).Perm (allEdges 6)) :
    False := by
  have hl := hc.length_eq
  have hfixed := perfect_length fixed hf
  have hchosen := family_size chosen hp
  have htotal : (allEdges 6).length = 66 := by decide
  rw [List.length_append, List.length_append, List.length_map, hfixed, hchosen, htotal] at hl
  have hpair : chosen.length = 6 - 1 := by omega
  exact no_one_fixed_order_twelve ⟨fixed, chosen, hf, hp, hpair, hinv, hc⟩

#print axioms blocks_product_mod_four
#print axioms no_one_fixed_order_twelve_of_partition

end OneFixedColor

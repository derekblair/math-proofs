import Mathproofs.Combinatorics.TernaryTokushige7Coalesced
import Mathproofs.Combinatorics.TernaryTokushigeBlockCheck

/-!
# Tokushige's problem for k = 7: a kernel walk over the normal-form profiles

`Tokushige7.statement7_iff_uncertified` reduces Statement 7 to the profiles in normal form that
are not certified (`Tokushige7.Certified7`). This file decides certification profile by profile,
by kernel evaluation, and proves the evaluation sound.

A *prefix* fixes `n₀, n₁, n₂`. The walk `segR` visits the profiles of a prefix in lexicographic
order of `n₃, …, n₇` (each at most `n₀` and at most what is left of `22`), with `n₈` the rest.
For every profile in normal form it reads one certificate code (`leafE`):

* `0`: the profile is stored in the search tree `R` under its key (`resOK`);
* `1 + idx`: the profile has the accepted shape of index `idx` in the search tree `T`
  (`shapeOK`);
* `1 + idx + 512 · (1 + PH + 3⁹ · (G + 2⁹ · LB))`: the coalescing with labels `LB`, merged labels
  `G` and phases `PH` (`TokushigeBlockCheck`) has the accepted block shape of index `idx` and
  passes the bands of the first three centres (`coal`).

* `segGood_of`: if the walk of a range of `n₃` succeeds, every profile of that range in normal
  form is certified or stored in `R` (`SegGood` for `R.vals`).
* `mem_enumPre`: `enumPre` lists the prefixes of all normal-form profiles.
* `good_of_normalForm`: if the walk succeeds for every prefix of `enumPre` (`AllPre`), every
  profile of sum `22` in normal form is certified or listed (`Good`).
-/

namespace Tokushige7Walk
open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct TokushigeBlocks
open TokushigeSymmetry TokushigeBlockCheck Tokushige7

/-! ## Sorting, as `shapeOf` does -/

/-- Insert `x` before the first entry that is at least `x`. -/
noncomputable def insN (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

/-- The nonzero entries of `l`, inserted from the right. -/
noncomputable def sortNZ (l : List Nat) : List Nat :=
  List.rec [] (fun y _ ih => Bool.rec (insN y ih) ih (Nat.beq y 0)) l

theorem insN_cons (x y : Nat) (ys : List Nat) :
    insN x (y :: ys) = if x ≤ y then x :: y :: ys else y :: insN x ys := by
  show (Bool.rec (y :: insN x ys) (x :: y :: ys) (Nat.ble x y) : List Nat) = _
  rw [brec_ble]

theorem sortNZ_cons (y : Nat) (l : List Nat) :
    sortNZ (y :: l) = if y = 0 then sortNZ l else insN y (sortNZ l) := by
  show (Bool.rec (insN y (sortNZ l)) (sortNZ l) (Nat.beq y 0) : List Nat) = _
  rw [brec_beq]

theorem map_insertBy (n : Fin 9 → Nat) (t : Fin 9) :
    ∀ L : List (Fin 9), (insertBy n t L).map n = insN (n t) (L.map n)
  | [] => rfl
  | s :: ss => by
    show (if n t ≤ n s then t :: s :: ss else s :: insertBy n t ss).map n =
      insN (n t) (n s :: ss.map n)
    rw [insN_cons]
    by_cases h : n t ≤ n s
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, List.map_cons, map_insertBy n t ss]

theorem sortNZ_map (n : Fin 9 → Nat) :
    ∀ L : List (Fin 9),
      ((L.filter fun t => n t != 0).foldr (insertBy n) []).map n = sortNZ (L.map n)
  | [] => rfl
  | t :: L => by
    rw [List.map_cons, sortNZ_cons]
    by_cases h : n t = 0
    · rw [ite_eq_left h, List.filter_cons_of_neg (by simp [h]), sortNZ_map n L]
    · rw [ite_eq_right h, List.filter_cons_of_pos (by simp [h]), List.foldr_cons, map_insertBy,
        sortNZ_map n L]

/-- The shape is the sorted nonzero entries. -/
theorem shapeOf_eq (n : Fin 9 → Nat) : shapeOf n = sortNZ ((List.finRange 9).map n) :=
  sortNZ_map n (List.finRange 9)

theorem map_finRange9 (f : Fin 9 → Nat) :
    (List.finRange 9).map f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8] := rfl

theorem mem_insN (x : Nat) : ∀ (l : List Nat) (z : Nat), z ∈ insN x l → z = x ∨ z ∈ l
  | [], z, h => by
    have h' : z ∈ [x] := h
    rcases List.mem_cons.mp h' with e | h''
    · exact Or.inl e
    · cases h''
  | y :: ys, z, h => by
    rw [insN_cons] at h
    split at h
    · rcases List.mem_cons.mp h with e | h'
      · exact Or.inl e
      · exact Or.inr h'
    · rcases List.mem_cons.mp h with e | h'
      · exact Or.inr (List.mem_cons.mpr (Or.inl e))
      · rcases mem_insN x ys z h' with e | h''
        · exact Or.inl e
        · exact Or.inr (List.mem_cons.mpr (Or.inr h''))

theorem mem_sortNZ : ∀ (l : List Nat) (z : Nat), z ∈ sortNZ l → z ≠ 0
  | [], _, h => by cases h
  | y :: l, z, h => by
    rw [sortNZ_cons] at h
    split at h
    · exact mem_sortNZ l z h
    · rename_i hy
      rcases mem_insN y _ z h with e | h'
      · rw [e]
        exact hy
      · exact mem_sortNZ l z h'

/-! ## Lists of numbers -/

theorem of_false_eq_true {P : Prop} (h : false = true) : P := by cases h

/-- Equality of lists of numbers. -/
noncomputable def eqL (a : List Nat) : List Nat → Bool :=
  List.rec (fun b => List.rec true (fun _ _ _ => false) b)
    (fun x _ ih b => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) b) a

theorem eqL_eq : ∀ a b : List Nat, eqL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => of_false_eq_true h
  | _ :: _, [], h => of_false_eq_true h
  | x :: xs, y :: ys, h => by
    have h' : (Bool.rec false (eqL xs ys) (Nat.beq x y) : Bool) = true := h
    rw [brec_beq] at h'
    by_cases hxy : x = y
    · rw [ite_eq_left hxy] at h'
      rw [hxy, eqL_eq xs ys h']
    · rw [ite_eq_right hxy] at h'
      exact absurd h' (by decide)

/-! ## Search trees -/

/-- A binary search tree from numbers to lists of numbers. A lookup visits one node per level,
so the kernel's reduction stays shallow however many lists the tree holds. -/
inductive ST where
  | leaf
  | node (l : ST) (k : Nat) (v : List Nat) (r : ST)

/-- The list stored under the key `i`, or `[0]` if there is none. -/
noncomputable def ST.find (t : ST) (i : Nat) : List Nat :=
  ST.rec (motive := fun _ => Nat → List Nat) (fun _ => [0])
    (fun _ k v _ ihl ihr i =>
      Bool.rec (Bool.rec (ihr i) v (Nat.beq i k)) (ihl i) (Nat.ble (Nat.add i 1) k)) t i

/-- The lists stored in the tree, in the order of their keys. -/
def ST.vals : ST → List (List Nat)
  | .leaf => []
  | .node l _ v r => l.vals ++ v :: r.vals

theorem ST.find_mem (t : ST) (i : Nat) : t.find i = [0] ∨ t.find i ∈ t.vals := by
  induction t generalizing i with
  | leaf => exact Or.inl rfl
  | node l k v r ihl ihr =>
    have e : (ST.node l k v r).find i =
        if i + 1 ≤ k then l.find i else if i = k then v else r.find i := by
      show (Bool.rec (Bool.rec (r.find i) v (Nat.beq i k)) (l.find i) (Nat.ble (i + 1) k) :
        List Nat) = _
      rw [brec_ble, brec_beq]
    rw [e]
    show _ ∨ _ ∈ l.vals ++ v :: r.vals
    split
    · rcases ihl i with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_append.mpr (Or.inl h))
    · split
      · exact Or.inr (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))
      · rcases ihr i with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr h))))

/-- The tree stores `l` under the key `i`. -/
noncomputable def ST.has (t : ST) (i : Nat) (l : List Nat) : Bool := eqL l (t.find i)

theorem ST.has_sound {t : ST} {i : Nat} {l : List Nat} (h : t.has i l = true) :
    l = [0] ∨ l ∈ t.vals := by
  rw [eqL_eq _ _ h]
  exact t.find_mem i

/-- The sorted nonzero entries of `l` are the shape of index `idx`. -/
noncomputable def shapeOK (T : ST) (l : List Nat) (idx : Nat) : Bool := T.has idx (sortNZ l)

theorem shapeOK_sound {T : ST} (hT : ∀ v ∈ T.vals, v ∈ acceptedShapes7) {l : List Nat}
    {idx : Nat} (h : shapeOK T l idx = true) : sortNZ l ∈ acceptedShapes7 := by
  rcases ST.has_sound h with h0 | h0
  · have h1 : (0 : Nat) ∈ sortNZ l := by
      rw [h0]
      exact List.mem_cons.mpr (Or.inl rfl)
    exact absurd rfl (mem_sortNZ l 0 h1)
  · exact hT _ h0

/-! ## Profiles -/

/-- The profile with entries `n₀, …, n₈`. -/
def vec9 (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat) (t : Fin 9) : Nat :=
  [n0, n1, n2, n3, n4, n5, n6, n7, n8].getD t.val 0

theorem vec9_eta (n : Fin 9 → Nat) :
    vec9 (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) = n := by
  funext t
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | i, hi⟩
  all_goals first | rfl | exact absurd hi (by omega)

/-- The profile packed in base `32`. -/
def pack9 (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat) : Nat :=
  Nat.add n0 (Nat.mul 32 (Nat.add n1 (Nat.mul 32 (Nat.add n2 (Nat.mul 32 (Nat.add n3 (Nat.mul 32
    (Nat.add n4 (Nat.mul 32 (Nat.add n5 (Nat.mul 32 (Nat.add n6 (Nat.mul 32 (Nat.add n7
      (Nat.mul 32 n8)))))))))))))))

theorem dig_pack_zero (a b : Nat) (ha : a < 32) : dig 32 (a + 32 * b) 0 = a := by
  show (a + 32 * b) / 32 ^ 0 % 32 = a
  rw [Nat.pow_zero, Nat.div_one]
  omega

theorem dig_pack_succ (a b i : Nat) (ha : a < 32) : dig 32 (a + 32 * b) (i + 1) = dig 32 b i := by
  show (a + 32 * b) / 32 ^ (i + 1) % 32 = b / 32 ^ i % 32
  rw [Nat.pow_succ, Nat.mul_comm (32 ^ i) 32, ← Nat.div_div_eq_div_mul]
  have e : (a + 32 * b) / 32 = b := by omega
  rw [e]

theorem dig_lt_zero (a : Nat) (ha : a < 32) : dig 32 a 0 = a := by
  show a / 32 ^ 0 % 32 = a
  rw [Nat.pow_zero, Nat.div_one]
  omega

theorem pack9_eq (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat) :
    pack9 n0 n1 n2 n3 n4 n5 n6 n7 n8 = n0 + 32 * (n1 + 32 * (n2 + 32 * (n3 + 32 * (n4 + 32 *
      (n5 + 32 * (n6 + 32 * (n7 + 32 * n8))))))) := rfl

theorem nOf_pack9 {n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat} (h0 : n0 < 32) (h1 : n1 < 32) (h2 : n2 < 32)
    (h3 : n3 < 32) (h4 : n4 < 32) (h5 : n5 < 32) (h6 : n6 < 32) (h7 : n7 < 32) (h8 : n8 < 32) :
    nOf (pack9 n0 n1 n2 n3 n4 n5 n6 n7 n8) = vec9 n0 n1 n2 n3 n4 n5 n6 n7 n8 := by
  funext t
  rcases t with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | i, hi⟩
  · show dig 32 (pack9 n0 n1 n2 n3 n4 n5 n6 n7 n8) 0 = n0
    rw [pack9_eq, dig_pack_zero _ _ h0]
  · show dig 32 (pack9 n0 n1 n2 n3 n4 n5 n6 n7 n8) (0 + 1) = n1
    rw [pack9_eq, dig_pack_succ _ _ _ h0, dig_pack_zero _ _ h1]
  · show dig 32 (pack9 n0 n1 n2 n3 n4 n5 n6 n7 n8) (0 + 1 + 1) = n2
    rw [pack9_eq, dig_pack_succ _ _ _ h0, dig_pack_succ _ _ _ h1, dig_pack_zero _ _ h2]
  · show dig 32 (pack9 n0 n1 n2 n3 n4 n5 n6 n7 n8) (0 + 1 + 1 + 1) = n3
    rw [pack9_eq, dig_pack_succ _ _ _ h0, dig_pack_succ _ _ _ h1, dig_pack_succ _ _ _ h2,
      dig_pack_zero _ _ h3]
  · show dig 32 (pack9 n0 n1 n2 n3 n4 n5 n6 n7 n8) (0 + 1 + 1 + 1 + 1) = n4
    rw [pack9_eq, dig_pack_succ _ _ _ h0, dig_pack_succ _ _ _ h1, dig_pack_succ _ _ _ h2,
      dig_pack_succ _ _ _ h3, dig_pack_zero _ _ h4]
  · show dig 32 (pack9 n0 n1 n2 n3 n4 n5 n6 n7 n8) (0 + 1 + 1 + 1 + 1 + 1) = n5
    rw [pack9_eq, dig_pack_succ _ _ _ h0, dig_pack_succ _ _ _ h1, dig_pack_succ _ _ _ h2,
      dig_pack_succ _ _ _ h3, dig_pack_succ _ _ _ h4, dig_pack_zero _ _ h5]
  · show dig 32 (pack9 n0 n1 n2 n3 n4 n5 n6 n7 n8) (0 + 1 + 1 + 1 + 1 + 1 + 1) = n6
    rw [pack9_eq, dig_pack_succ _ _ _ h0, dig_pack_succ _ _ _ h1, dig_pack_succ _ _ _ h2,
      dig_pack_succ _ _ _ h3, dig_pack_succ _ _ _ h4, dig_pack_succ _ _ _ h5,
      dig_pack_zero _ _ h6]
  · show dig 32 (pack9 n0 n1 n2 n3 n4 n5 n6 n7 n8) (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = n7
    rw [pack9_eq, dig_pack_succ _ _ _ h0, dig_pack_succ _ _ _ h1, dig_pack_succ _ _ _ h2,
      dig_pack_succ _ _ _ h3, dig_pack_succ _ _ _ h4, dig_pack_succ _ _ _ h5,
      dig_pack_succ _ _ _ h6, dig_pack_zero _ _ h7]
  · show dig 32 (pack9 n0 n1 n2 n3 n4 n5 n6 n7 n8) (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = n8
    rw [pack9_eq, dig_pack_succ _ _ _ h0, dig_pack_succ _ _ _ h1, dig_pack_succ _ _ _ h2,
      dig_pack_succ _ _ _ h3, dig_pack_succ _ _ _ h4, dig_pack_succ _ _ _ h5,
      dig_pack_succ _ _ _ h6, dig_pack_succ _ _ _ h7, dig_lt_zero _ h8]
  · exact absurd hi (by omega)

/-- The key of a profile in a search tree: the counts as digits in base `32`, `n₀` the most
significant, so that the keys follow the lexicographic order of the profiles. -/
def key9 (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat) : Nat := pack9 n8 n7 n6 n5 n4 n3 n2 n1 n0

/-! ## The certificate of one profile -/

/-- `x && y && z`. -/
noncomputable def and3 (x y z : Bool) : Bool := Bool.rec false (Bool.rec false z y) x

theorem and3_eq (x y z : Bool) : and3 x y z = true ↔ x = true ∧ y = true ∧ z = true := by
  cases x <;> cases y <;> cases z <;> decide

/-- A coalescing passes: well-formed labels, an accepted block shape, the bands. -/
noncomputable def coal (T : ST) (NP LB G PH idx : Nat) : Bool :=
  and3 (vOK LB G)
    (shapeOK T [szL NP LB G 0, szL NP LB G 1, szL NP LB G 2, szL NP LB G 3, szL NP LB G 4,
      szL NP LB G 5, szL NP LB G 6, szL NP LB G 7, szL NP LB G 8] idx)
    (bands 7 NP LB G PH)

theorem coal_sound {T : ST} (hT : ∀ v ∈ T.vals, v ∈ acceptedShapes7) {NP LB G PH idx : Nat}
    (h : coal T NP LB G PH idx = true) : Certified7 (nOf NP) := by
  obtain ⟨hV, hS, hB⟩ := (and3_eq _ _ _).mp h
  refine Or.inr ⟨βOf LB, φOf PH, ?_, bands_sound hV hB⟩
  rw [shapeOf_eq, map_finRange9]
  simp only [blockSize_eq NP hV]
  exact shapeOK_sound hT hS

/-- The certificate `x ≠ 0` of the profile `n₀, …, n₈`, less one. -/
noncomputable def leafC (T : ST) (n0 n1 n2 n3 n4 n5 n6 n7 n8 x : Nat) : Bool :=
  Bool.rec
    (coal T (pack9 n0 n1 n2 n3 n4 n5 n6 n7 n8)
      (Nat.div (Nat.div (Nat.sub (Nat.div x 512) 1) 19683) 512)
      (Nat.mod (Nat.div (Nat.sub (Nat.div x 512) 1) 19683) 512)
      (Nat.mod (Nat.sub (Nat.div x 512) 1) 19683) (Nat.mod x 512))
    (shapeOK T [n0, n1, n2, n3, n4, n5, n6, n7, n8] (Nat.mod x 512))
    (Nat.beq (Nat.div x 512) 0)

theorem leafC_sound {T : ST} (hT : ∀ v ∈ T.vals, v ∈ acceptedShapes7)
    {n0 n1 n2 n3 n4 n5 n6 n7 n8 x : Nat} (h0 : n0 < 32) (h1 : n1 < 32) (h2 : n2 < 32)
    (h3 : n3 < 32) (h4 : n4 < 32) (h5 : n5 < 32) (h6 : n6 < 32) (h7 : n7 < 32) (h8 : n8 < 32)
    (h : leafC T n0 n1 n2 n3 n4 n5 n6 n7 n8 x = true) :
    Certified7 (vec9 n0 n1 n2 n3 n4 n5 n6 n7 n8) := by
  unfold leafC at h
  rw [brec_beq] at h
  split at h
  · refine Or.inl ?_
    rw [shapeOf_eq, map_finRange9]
    exact shapeOK_sound hT h
  · rw [← nOf_pack9 h0 h1 h2 h3 h4 h5 h6 h7 h8]
    exact coal_sound hT h

/-! ## The walk -/

/-- `Lex4` as a Boolean: `(a₁, a₂, a₃, a₄) ≥ (b₁, b₂, b₃, b₄)` lexicographically. -/
noncomputable def lexB (a1 a2 a3 a4 b1 b2 b3 b4 : Nat) : Bool :=
  Bool.rec (Bool.rec false (Bool.rec (Bool.rec false (Bool.rec (Bool.rec false (Nat.ble b4 a4)
    (Nat.beq b3 a3)) true (Nat.ble (Nat.add b3 1) a3)) (Nat.beq b2 a2)) true
    (Nat.ble (Nat.add b2 1) a2)) (Nat.beq b1 a1)) true (Nat.ble (Nat.add b1 1) a1)

theorem lexB_of_lex4 {a1 a2 a3 a4 b1 b2 b3 b4 : Nat} (h : Lex4 a1 a2 a3 a4 b1 b2 b3 b4) :
    lexB a1 a2 a3 a4 b1 b2 b3 b4 = true := by
  unfold Lex4 at h
  show (Bool.rec (Bool.rec false (Bool.rec (Bool.rec false (Bool.rec (Bool.rec false
    (Nat.ble b4 a4) (Nat.beq b3 a3)) true (Nat.ble (b3 + 1) a3)) (Nat.beq b2 a2)) true
    (Nat.ble (b2 + 1) a2)) (Nat.beq b1 a1)) true (Nat.ble (b1 + 1) a1) : Bool) = true
  rw [brec_ble]
  by_cases c1 : b1 + 1 ≤ a1
  · rw [ite_eq_left c1]
  rw [ite_eq_right c1, brec_beq, ite_eq_left (show b1 = a1 by omega), brec_ble]
  by_cases c2 : b2 + 1 ≤ a2
  · rw [ite_eq_left c2]
  rw [ite_eq_right c2, brec_beq, ite_eq_left (show b2 = a2 by omega), brec_ble]
  by_cases c3 : b3 + 1 ≤ a3
  · rw [ite_eq_left c3]
  rw [ite_eq_right c3, brec_beq, ite_eq_left (show b3 = a3 by omega)]
  exact Nat.ble_eq_true_of_le (by omega)

/-- The profile is stored in the search tree `R` under its key. -/
noncomputable def resOK (R : ST) (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat) : Bool :=
  R.has (key9 n0 n1 n2 n3 n4 n5 n6 n7 n8) [n0, n1, n2, n3, n4, n5, n6, n7, n8]

theorem resOK_sound {R : ST} {n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat}
    (h : resOK R n0 n1 n2 n3 n4 n5 n6 n7 n8 = true) :
    [n0, n1, n2, n3, n4, n5, n6, n7, n8] ∈ R.vals :=
  (ST.has_sound h).resolve_left (by intro e; cases e)

/-- A profile is *good* for the list `R` when it is certified or listed in `R`. -/
def Good (R : List (List Nat)) (n : Fin 9 → Nat) : Prop :=
  Certified7 n ∨ (List.finRange 9).map n ∈ R

/-- One profile with `n₈ ≤ n₀`: in normal form it reads a certificate code. -/
noncomputable def leaf (T R : ST) (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat) (cs : List Nat) :
    Option (List Nat) :=
  Bool.rec (some cs)
    (List.rec none (fun c cs' _ =>
      Bool.rec (Bool.rec none (some cs') (leafC T n0 n1 n2 n3 n4 n5 n6 n7 n8 (Nat.sub c 1)))
        (Bool.rec none (some cs') (resOK R n0 n1 n2 n3 n4 n5 n6 n7 n8)) (Nat.beq c 0)) cs)
    (lexB n1 n3 n4 n5 n2 n6 n8 n7)

/-- One profile. -/
noncomputable def leafE (T R : ST) (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat) (cs : List Nat) :
    Option (List Nat) :=
  Bool.rec (some cs) (leaf T R n0 n1 n2 n3 n4 n5 n6 n7 n8 cs) (Nat.ble n8 n0)

theorem leafE_sound {T : ST} (hT : ∀ v ∈ T.vals, v ∈ acceptedShapes7) {R : ST}
    {n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat} {cs cs' : List Nat}
    (h : leafE T R n0 n1 n2 n3 n4 n5 n6 n7 n8 cs = some cs') (hn0 : n0 < 32) (hn1 : n1 < 32)
    (hn2 : n2 < 32) (h3 : n3 ≤ n0) (h4 : n4 ≤ n0) (h5 : n5 ≤ n0) (h6 : n6 ≤ n0) (h7 : n7 ≤ n0)
    (h8 : n8 ≤ n0) (hl : Lex4 n1 n3 n4 n5 n2 n6 n8 n7) :
    Good R.vals (vec9 n0 n1 n2 n3 n4 n5 n6 n7 n8) := by
  have e8 : Nat.ble n8 n0 = true := Nat.ble_eq_true_of_le h8
  have el : lexB n1 n3 n4 n5 n2 n6 n8 n7 = true := lexB_of_lex4 hl
  have h' : (List.rec none (fun c cs' _ =>
      Bool.rec (Bool.rec none (some cs') (leafC T n0 n1 n2 n3 n4 n5 n6 n7 n8 (Nat.sub c 1)))
        (Bool.rec none (some cs') (resOK R n0 n1 n2 n3 n4 n5 n6 n7 n8)) (Nat.beq c 0))
      cs : Option (List Nat)) = some cs' := by
    unfold leafE leaf at h
    rw [e8, el] at h
    exact h
  cases cs with
  | nil => cases h'
  | cons c cs'' =>
    have h'' : (Bool.rec (Bool.rec none (some cs'') (leafC T n0 n1 n2 n3 n4 n5 n6 n7 n8
        (Nat.sub c 1))) (Bool.rec none (some cs'') (resOK R n0 n1 n2 n3 n4 n5 n6 n7 n8))
        (Nat.beq c 0) : Option (List Nat)) = some cs' := h'
    cases hc : Nat.beq c 0
    · rw [hc] at h''
      cases hL : leafC T n0 n1 n2 n3 n4 n5 n6 n7 n8 (Nat.sub c 1)
      · rw [hL] at h''
        cases h''
      · exact Or.inl (leafC_sound hT hn0 hn1 hn2 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) hL)
    · rw [hc] at h''
      cases hM : resOK R n0 n1 n2 n3 n4 n5 n6 n7 n8
      · rw [hM] at h''
        cases h''
      · refine Or.inr ?_
        rw [map_finRange9]
        exact resOK_sound hM

/-- `f x, f (x + 1), …, f (x + k - 1)`, threading the certificate list. -/
noncomputable def forUp (f : Nat → List Nat → Option (List Nat)) (k : Nat) :
    Nat → List Nat → Option (List Nat) :=
  Nat.rec (motive := fun _ => Nat → List Nat → Option (List Nat)) (fun _ cs => some cs)
    (fun _ ih x cs => Option.rec none (fun cs' => ih (Nat.add x 1) cs') (f x cs)) k

theorem forUp_succ (f : Nat → List Nat → Option (List Nat)) (k x : Nat) (cs : List Nat) :
    forUp f (k + 1) x cs = Option.rec none (fun cs' => forUp f k (x + 1) cs') (f x cs) := rfl

/-- A successful loop succeeds at every index. -/
theorem forUp_some {f : Nat → List Nat → Option (List Nat)} :
    ∀ {k x : Nat} {cs cs' : List Nat}, forUp f k x cs = some cs' →
      ∀ i, x ≤ i → i < x + k → ∃ c1 c2, f i c1 = some c2
  | 0, _, _, _, _, _, h1, h2 => absurd h2 (by omega)
  | k + 1, x, cs, cs', h, i, h1, h2 => by
    rw [forUp_succ] at h
    cases hf : f x cs with
    | none =>
      rw [hf] at h
      cases h
    | some c2 =>
      rw [hf] at h
      by_cases hi : i = x
      · exact ⟨cs, c2, hi ▸ hf⟩
      · exact forUp_some (h : forUp f k (x + 1) c2 = some cs') i (by omega) (by omega)

/-- The walk of the profiles with prefix `n₀, n₁, n₂` and `lo ≤ n₃ < lo + cnt`, where
`r = 22 − n₀ − n₁ − n₂`. -/
noncomputable def segR (T R : ST) (n0 n1 n2 r lo cnt : Nat) (cs : List Nat) :
    Option (List Nat) :=
  forUp (fun n3 cs => forUp (fun n4 cs => forUp (fun n5 cs => forUp (fun n6 cs =>
    forUp (fun n7 cs =>
      leafE T R n0 n1 n2 n3 n4 n5 n6 n7
        (Nat.sub (Nat.sub (Nat.sub (Nat.sub (Nat.sub r n3) n4) n5) n6) n7) cs)
    (Nat.add (mn (Nat.sub (Nat.sub (Nat.sub (Nat.sub r n3) n4) n5) n6) n0) 1) 0 cs)
    (Nat.add (mn (Nat.sub (Nat.sub (Nat.sub r n3) n4) n5) n0) 1) 0 cs)
    (Nat.add (mn (Nat.sub (Nat.sub r n3) n4) n0) 1) 0 cs)
    (Nat.add (mn (Nat.sub r n3) n0) 1) 0 cs) cnt lo cs

/-- Every profile in normal form with prefix `n₀, n₁, n₂` and `lo ≤ n₃ < lo + cnt` is good. -/
def SegGood (R : List (List Nat)) (n0 n1 n2 lo cnt : Nat) : Prop :=
  ∀ n3 n4 n5 n6 n7 n8 : Nat, lo ≤ n3 → n3 < lo + cnt →
    n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 = 22 →
    n3 ≤ n0 → n4 ≤ n0 → n5 ≤ n0 → n6 ≤ n0 → n7 ≤ n0 → n8 ≤ n0 →
    Lex4 n1 n3 n4 n5 n2 n6 n8 n7 → Good R (vec9 n0 n1 n2 n3 n4 n5 n6 n7 n8)

theorem mn_eq (a b : Nat) : mn a b = a - (a - b) := rfl

/-- **Soundness of the walk.** -/
theorem segGood_of {T : ST} (hT : ∀ v ∈ T.vals, v ∈ acceptedShapes7) {R : ST}
    {n0 n1 n2 lo cnt : Nat} {cs cs' : List Nat} (hn0 : n0 < 32) (hn1 : n1 < 32) (hn2 : n2 < 32)
    (h : segR T R n0 n1 n2 (22 - n0 - n1 - n2) lo cnt cs = some cs') :
    SegGood R.vals n0 n1 n2 lo cnt := by
  intro n3 n4 n5 n6 n7 n8 hlo hhi hsum h3 h4 h5 h6 h7 h8 hlex
  obtain ⟨c3, d3, e3⟩ := forUp_some h n3 hlo hhi
  obtain ⟨c4, d4, e4⟩ := forUp_some e3 n4 (Nat.zero_le _)
    (by show n4 < 0 + (mn (22 - n0 - n1 - n2 - n3) n0 + 1); rw [mn_eq]; omega)
  obtain ⟨c5, d5, e5⟩ := forUp_some e4 n5 (Nat.zero_le _)
    (by show n5 < 0 + (mn (22 - n0 - n1 - n2 - n3 - n4) n0 + 1); rw [mn_eq]; omega)
  obtain ⟨c6, d6, e6⟩ := forUp_some e5 n6 (Nat.zero_le _)
    (by show n6 < 0 + (mn (22 - n0 - n1 - n2 - n3 - n4 - n5) n0 + 1); rw [mn_eq]; omega)
  obtain ⟨c7, d7, e7⟩ := forUp_some e6 n7 (Nat.zero_le _)
    (by show n7 < 0 + (mn (22 - n0 - n1 - n2 - n3 - n4 - n5 - n6) n0 + 1); rw [mn_eq]; omega)
  have e8 : leafE T R n0 n1 n2 n3 n4 n5 n6 n7 n8 c7 = some d7 := by
    rw [← show 22 - n0 - n1 - n2 - n3 - n4 - n5 - n6 - n7 = n8 by omega]
    exact e7
  exact leafE_sound hT e8 hn0 hn1 hn2 h3 h4 h5 h6 h7 h8 hlex

theorem segGood_join {R : List (List Nat)} {n0 n1 n2 lo a b : Nat}
    (h1 : SegGood R n0 n1 n2 lo a) (h2 : SegGood R n0 n1 n2 (lo + a) b) :
    SegGood R n0 n1 n2 lo (a + b) := by
  intro n3 n4 n5 n6 n7 n8 hlo hhi
  by_cases h : n3 < lo + a
  · exact h1 n3 n4 n5 n6 n7 n8 hlo h
  · exact h2 n3 n4 n5 n6 n7 n8 (by omega) (by omega)

/-! ## The prefixes -/

/-- Every profile in normal form with prefix `n₀, n₁, n₂` is good. -/
def PrefixGood (R : List (List Nat)) (n0 n1 n2 : Nat) : Prop :=
  SegGood R n0 n1 n2 0 (min (22 - n0 - n1 - n2) n0 + 1)

/-- Every prefix of the list is good. -/
def AllPre (R : List (List Nat)) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | p :: ps => PrefixGood R p.1 p.2.1 p.2.2 ∧ AllPre R ps

theorem allPre_append {R : List (List Nat)} :
    ∀ {L M : List (Nat × Nat × Nat)}, AllPre R L → AllPre R M → AllPre R (L ++ M)
  | [], _, _, hM => hM
  | _ :: _, _, hL, hM => ⟨hL.1, allPre_append hL.2 hM⟩

theorem allPre_mem {R : List (List Nat)} :
    ∀ {L : List (Nat × Nat × Nat)}, AllPre R L → ∀ {p}, p ∈ L → PrefixGood R p.1 p.2.1 p.2.2
  | [], _, _, hp => by cases hp
  | q :: L, hL, p, hp => by
    rcases List.mem_cons.mp hp with e | hp'
    · rw [e]
      exact hL.1
    · exact allPre_mem hL.2 hp'

/-- The prefixes `n₀, n₁, n₂` of the profiles in normal form. -/
def enumPre : List (Nat × Nat × Nat) :=
  (List.range 23).flatMap fun n0 => (List.range (n0 + 1)).flatMap fun n1 =>
    ((List.range (n1 + 1)).filter fun n2 =>
      decide (3 ≤ n0 ∧ n0 + n1 + n2 ≤ 22 ∧ 22 - n0 - n1 - n2 ≤ 6 * n0)).map fun n2 => (n0, n1, n2)

theorem mem_enumPre {n0 n1 n2 : Nat} (h3 : 3 ≤ n0) (h22 : n0 + n1 + n2 ≤ 22) (h1 : n1 ≤ n0)
    (h2 : n2 ≤ n1) (h6 : 22 - n0 - n1 - n2 ≤ 6 * n0) : (n0, n1, n2) ∈ enumPre := by
  refine List.mem_flatMap.mpr ⟨n0, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨n1, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_map.mpr ⟨n2, List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨h3, h22, h6⟩⟩, rfl⟩

/-- **Every profile in normal form is good**, if every prefix is. -/
theorem good_of_normalForm {R : List (List Nat)} (hR : AllPre R enumPre) (n : Fin 9 → Nat)
    (hs : sum9 n = 22) (hnf : NormalForm n) : Good R n := by
  obtain ⟨hmax, hlex⟩ := hnf
  have h1 := hmax 1
  have h2 := hmax 2
  have h3 := hmax 3
  have h4 := hmax 4
  have h5 := hmax 5
  have h6 := hmax 6
  have h7 := hmax 7
  have h8 := hmax 8
  have hsum : n 0 + n 1 + n 2 + n 3 + n 4 + n 5 + n 6 + n 7 + n 8 = 22 := hs
  have h21 : n 2 ≤ n 1 := by
    unfold Lex4 at hlex
    omega
  have hP := allPre_mem hR (mem_enumPre (n0 := n 0) (n1 := n 1) (n2 := n 2) (by omega) (by omega)
    h1 h21 (by omega))
  rw [← vec9_eta n]
  exact hP (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) (Nat.zero_le _)
    (by show n 3 < 0 + (min (22 - n 0 - n 1 - n 2) (n 0) + 1); omega) hsum h3 h4 h5 h6 h7 h8 hlex

end Tokushige7Walk

#print axioms Tokushige7Walk.shapeOK_sound
#print axioms Tokushige7Walk.leafC_sound
#print axioms Tokushige7Walk.segGood_of
#print axioms Tokushige7Walk.good_of_normalForm

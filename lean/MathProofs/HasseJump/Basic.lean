import MathProofs.HasseTreedepth.Extensions
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Defs.Unbundled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Bumps, positions and linear extensions

A *bump* of a list `w` under a relation `lt` is a consecutive pair `a`, `b` of `w` with `lt a b`;
`bumps lt w` counts them. A linear extension of the whole type given as a list
(`HasseTreedepth.exts`) and a *dense position map* (`Dense`) respecting `lt` are two ways of
writing the same thing: `posUnder w` and `listUnder` are inverse on extensions, so both count the
extensions (`card_extPos`), and the bumps of an extension without repetitions are counted by
the elements whose successor in `w` is above them, which is the size of its bump set as in the
research note (`bumps_eq_card`).
-/

namespace HasseJump

open Finset

/-! ### Bumps -/

section Bumps

variable {X : Type*} {lt : X → X → Prop} [DecidableRel lt]

/-- The bumps of a list, with a given element in front of it. -/
def bumpsFrom (lt : X → X → Prop) [DecidableRel lt] (prev : X) : List X → ℕ
  | [] => 0
  | b :: l => (if lt prev b then 1 else 0) + bumpsFrom lt b l

/-- The bumps of a list: its consecutive pairs `a`, `b` with `lt a b`. -/
def bumps (lt : X → X → Prop) [DecidableRel lt] : List X → ℕ
  | [] => 0
  | a :: l => bumpsFrom lt a l

theorem bumps_nil : bumps lt [] = 0 := rfl

theorem bumps_singleton (a : X) : bumps lt [a] = 0 := rfl

theorem bumps_cons (a : X) (l : List X) : bumps lt (a :: l) = bumpsFrom lt a l := rfl

theorem bumps_cons_cons (a b : X) (l : List X) :
    bumps lt (a :: b :: l) = (if lt a b then 1 else 0) + bumps lt (b :: l) := rfl

theorem bumpsFrom_le : ∀ (l : List X) (prev : X), bumpsFrom lt prev l ≤ l.length := by
  intro l
  induction l with
  | nil =>
    intro prev
    show (0 : ℕ) ≤ 0
    exact le_rfl
  | cons b l ih =>
    intro prev
    have hb := ih b
    simp only [bumpsFrom, List.length_cons]
    split_ifs <;> omega

theorem bumps_le : ∀ w : List X, bumps lt w ≤ w.length := by
  intro w
  cases w with
  | nil => exact Nat.zero_le _
  | cons a l =>
    have h1 : bumpsFrom lt a l ≤ l.length := bumpsFrom_le (lt := lt) l a
    rw [bumps_cons]
    exact le_trans h1 (by simp only [List.length_cons]; exact Nat.le_add_right _ _)

/-- A list with two elements or more has strictly fewer bumps than elements. -/
theorem bumps_lt_length_of_two (a b : X) (l : List X) :
    bumps lt (a :: b :: l) < (a :: b :: l).length := by
  have := bumpsFrom_le (lt := lt) (b :: l) a
  simp only [bumps, List.length_cons] at this ⊢
  omega

end Bumps

/-! ### Positions -/

section Positions

variable [DecidableEq X]

/-- The element following `x` in `w`, if `x` is in `w` and is not last. -/
def nextOf (w : List X) (x : X) : Option X := (w.drop (w.idxOf x + 1)).head?

/-- The position map of a list: the index of `x` in `w`. -/
def posUnder (w : List X) (x : X) : ℕ := w.idxOf x

/-- A dense position map on `n` positions: injective, onto `{0, …, n - 1}`, bounded by `n`. -/
def Dense (n : ℕ) (f : X → ℕ) : Prop :=
  Function.Injective f ∧ (∀ k < n, ∃ a, f a = k) ∧ ∀ a, f a < n

open Classical in
/-- The element of position `k` of a position map that reaches every position below `n`. -/
noncomputable def place (pos : X → ℕ) {n : ℕ} (hsurj : ∀ k < n, ∃ a, pos a = k) (k : Fin n) : X :=
  Classical.choose (hsurj k k.isLt)

/-- The list placed by a position map that reaches every position below `n`. -/
noncomputable def listUnder (pos : X → ℕ) (n : ℕ) (hsurj : ∀ k < n, ∃ a, pos a = k) : List X :=
  List.ofFn (place pos hsurj)

/-- The elements of a list whose successor is above them. -/
def bumpStarts [Fintype X] (lt : X → X → Prop) [DecidableRel lt] (w : List X) : Finset X :=
  w.toFinset.filter fun x => ∃ y, nextOf w x = some y ∧ lt x y

/-- The bump set of a position map: the elements followed by a higher element. -/
def bumpSet [Fintype X] (R : X → X → Prop) [DecidableRel R] (pos : X → ℕ) : Finset X :=
  univ.filter fun a => ∃ b, pos a + 1 = pos b ∧ R a b

theorem idxOf_lt_length {w : List X} {x : X} (h : x ∈ w) : w.idxOf x < w.length :=
  List.idxOf_lt_length_iff.2 h

theorem mem_of_idxOf_lt_length {w : List X} {x : X} (h : w.idxOf x < w.length) : x ∈ w :=
  List.idxOf_lt_length_iff.1 h

theorem nextOf_of_notMem {w : List X} {x : X} (h : x ∉ w) : nextOf w x = none := by
  simp [nextOf, List.idxOf_of_notMem h]

theorem nextOf_cons {a : X} {w : List X} {x : X} :
    nextOf (a :: w) x = if a = x then w.head? else nextOf w x := by
  unfold nextOf
  by_cases h : a = x
  · subst h; simp
  · rw [List.idxOf_cons_ne w h, Nat.succ_eq_add_one, List.drop_succ_cons]
    simp [h]

theorem nextOf_eq_getElem? (w : List X) (x : X) : nextOf w x = w[w.idxOf x + 1]? := by
  simp [nextOf]

omit [DecidableEq X] in
theorem nodup_getElem?_inj {w : List X} (hw : w.Nodup) {i j : ℕ} (hi : i < w.length)
    (hj : j < w.length) (h : w[i]? = w[j]?) : i = j := by
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h
  exact hw.getElem_inj_iff.1 (by simpa using h)

/-- In a list without repetitions, the element of position `k` has index `k`. -/
theorem idxOf_of_getElem? {w : List X} (hw : w.Nodup) {k : ℕ} (hk : k < w.length) {x : X}
    (h : w[k]? = some x) : w.idxOf x = k :=
  nodup_getElem?_inj hw (idxOf_lt_length (List.mem_of_getElem? h)) hk
    ((List.getElem?_idxOf (List.mem_of_getElem? h)).trans h.symm)

/-- In a list without repetitions, `y` follows `x` exactly when both are in the list and their
positions are adjacent. -/
theorem nextOf_eq_some_iff {w : List X} (hw : w.Nodup) {x y : X} :
    nextOf w x = some y ↔ x ∈ w ∧ y ∈ w ∧ w.idxOf x + 1 = w.idxOf y := by
  rw [nextOf_eq_getElem?]
  constructor
  · intro h
    obtain ⟨hj, hyj⟩ := List.getElem?_eq_some_iff.mp h
    have hx : x ∈ w := mem_of_idxOf_lt_length (by omega)
    have hy : y ∈ w := by
      rw [← hyj]
      exact List.getElem_mem hj
    refine ⟨hx, hy, ?_⟩
    exact nodup_getElem?_inj hw hj (idxOf_lt_length hy)
      (by rw [h, List.getElem?_idxOf hy])
  · rintro ⟨hx, hy, hxy⟩
    rw [hxy, List.getElem?_idxOf hy]

theorem posUnder_injective_of_mem {w : List X} (hmem : ∀ x, x ∈ w) :
    Function.Injective (posUnder w) :=
  fun a _b hab => (List.idxOf_inj (hmem a)).1 hab

omit [DecidableEq X] in
theorem pos_place {pos : X → ℕ} {n : ℕ} (hsurj : ∀ k < n, ∃ a, pos a = k) (k : Fin n) :
    pos (place pos hsurj k) = k :=
  (hsurj k k.isLt).choose_spec

omit [DecidableEq X] in
theorem place_injective {pos : X → ℕ} {n : ℕ} (hsurj : ∀ k < n, ∃ a, pos a = k) :
    Function.Injective (place (X := X) pos hsurj) := by
  intro i j hij
  exact Fin.ext (by rw [← pos_place hsurj i, ← pos_place hsurj j, hij])

omit [DecidableEq X] in
theorem getElem?_listUnder (pos : X → ℕ) {n : ℕ} (hsurj : ∀ k < n, ∃ a, pos a = k) {k : ℕ}
    (hk : k < n) : (listUnder pos n hsurj)[k]? = some (place pos hsurj ⟨k, hk⟩) := by
  rw [listUnder, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]

omit [DecidableEq X] in
theorem length_listUnder (pos : X → ℕ) (n : ℕ) (hsurj : ∀ k < n, ∃ a, pos a = k) :
    (listUnder pos n hsurj).length = n := by
  rw [listUnder, List.length_ofFn]

omit [DecidableEq X] in
theorem nodup_listUnder (pos : X → ℕ) {n : ℕ} (hsurj : ∀ k < n, ∃ a, pos a = k) :
    (listUnder pos n hsurj).Nodup :=
  List.nodup_ofFn.2 (place_injective hsurj)

theorem listUnder_posUnder (w : List X) (hw : w.Nodup)
    (hsurj : ∀ k < w.length, ∃ a, posUnder w a = k) :
    listUnder (posUnder w) w.length hsurj = w := by
  have hl : (listUnder (posUnder w) w.length hsurj).length = w.length := length_listUnder _ _ _
  refine List.ext_getElem?' fun n hn => ?_
  have hn' : n < w.length := by rw [hl] at hn; omega
  rw [getElem?_listUnder _ hsurj hn']
  have hx : w[n]? = some w[n] := List.getElem?_eq_getElem hn'
  have hmemx : w[n] ∈ w := List.getElem_mem hn'
  have hix : posUnder w w[n] = n := idxOf_of_getElem? hw hn' hx
  have hip : posUnder w (place (posUnder w) hsurj ⟨n, hn'⟩) = n := pos_place hsurj _
  have key : w.idxOf w[n] = w.idxOf (place (posUnder w) hsurj ⟨n, hn'⟩) := hix.trans hip.symm
  have eqn : w[n] = place (posUnder w) hsurj ⟨n, hn'⟩ := (List.idxOf_inj hmemx).1 key
  exact (congrArg some eqn).symm.trans hx.symm

/-- A list without repetitions is the list placed by its own position map, at any length equal
to its own. -/
theorem listUnder_posUnder' (w : List X) (hw : w.Nodup) {n : ℕ} (hn : w.length = n)
    (hsurj : ∀ k < n, ∃ a, posUnder w a = k) :
    listUnder (posUnder w) n hsurj = w := by
  subst hn
  exact listUnder_posUnder w hw hsurj

/-- The list placed by a dense position map has that position map. -/
theorem posUnder_listUnder {pos : X → ℕ} {n : ℕ} (hinj : Function.Injective pos)
    (hsurj : ∀ k < n, ∃ a, pos a = k) (hbnd : ∀ a, pos a < n) :
    posUnder (listUnder pos n hsurj) = pos := by
  funext x
  have hx : pos x < n := hbnd x
  have hmem : place pos hsurj ⟨pos x, hx⟩ ∈ listUnder pos n hsurj := by
    rw [listUnder, List.mem_ofFn']
    exact ⟨_, rfl⟩
  have hkey := idxOf_of_getElem? (nodup_listUnder pos hsurj) (by rw [length_listUnder]; exact hx)
    (getElem?_listUnder pos hsurj hx)
  show (listUnder pos n hsurj).idxOf x = pos x
  conv_lhs => rw [show x = place pos hsurj ⟨pos x, hx⟩ from
    hinj (pos_place hsurj ⟨pos x, hx⟩).symm]
  exact hkey

end Positions

/-! ### Extensions as lists and as position maps -/

section Bridge

variable [DecidableEq X]

open HasseTreedepth

omit [DecidableEq X] in
/-- The list placed by a dense position map that respects `lt` is a linear extension. -/
theorem isExt_listUnder {lt : X → X → Prop} [Fintype X] (pos : X → ℕ) (n : ℕ)
    (hinj : Function.Injective pos) (hsurj : ∀ k < n, ∃ a, pos a = k) (hbnd : ∀ a, pos a < n)
    (hres : ∀ a b, lt a b → pos a < pos b) : IsExt lt univ (listUnder pos n hsurj) := by
  refine ⟨nodup_listUnder pos hsurj, ?_, ?_⟩
  · intro x
    simp only [listUnder, List.mem_ofFn', Set.mem_range, mem_univ]
    exact ⟨fun _ => trivial, fun _ => ⟨_, hinj (pos_place hsurj ⟨pos x, hbnd x⟩)⟩⟩
  · simp only [listUnder]
    refine List.pairwise_ofFn.2 fun i j hij hlt => ?_
    have h := hres _ _ hlt
    rw [pos_place hsurj i, pos_place hsurj j] at h
    have : (i : ℕ) < j := hij
    omega

/-- The position map of a linear extension of the whole type is dense and respects `lt`. -/
theorem posUnder_isExt {lt : X → X → Prop} [Std.Irrefl lt] [Fintype X] {w : List X}
    (h : IsExt lt univ w) :
    Dense w.length (posUnder w) ∧ ∀ a b, lt a b → posUnder w a < posUnder w b := by
  obtain ⟨hnd, hmem, hpw⟩ := h
  have hmem' : ∀ x, x ∈ w := fun x => (hmem x).2 (mem_univ _)
  refine ⟨⟨posUnder_injective_of_mem hmem', fun k hk => ⟨w[k],
      idxOf_of_getElem? hnd hk (List.getElem?_eq_getElem hk)⟩,
    fun a => idxOf_lt_length (hmem' a)⟩, ?_⟩
  intro a b hab
  by_contra hcon
  have hne : a ≠ b := fun e => irrefl_of lt a (e ▸ hab)
  have hlt : posUnder w b < posUnder w a := by
    have h1 : posUnder w a ≠ posUnder w b := fun e => hne ((List.idxOf_inj (hmem' a)).1 e)
    omega
  have hp := List.pairwise_iff_getElem.1 hpw (i := posUnder w b) (j := posUnder w a)
    (idxOf_lt_length (hmem' b)) (idxOf_lt_length (hmem' a)) hlt
  simp only [posUnder] at hp
  rw [List.getElem_idxOf (idxOf_lt_length (hmem' b)),
    List.getElem_idxOf (idxOf_lt_length (hmem' a))] at hp
  exact hp hab

/-- A linear extension of a finite type has one position per element. -/
theorem length_isExt {lt : X → X → Prop} [Fintype X] {w : List X} (h : IsExt lt univ w) :
    w.length = Fintype.card X := by
  obtain ⟨hnd, hmem, _⟩ := h
  have hu : w.toFinset = univ := by
    ext x
    rw [List.mem_toFinset]
    exact ⟨fun hx => (hmem x).1 hx, fun _ => (hmem x).2 (mem_univ _)⟩
  rw [← List.toFinset_card_of_nodup hnd, hu, card_univ]

/-- Extensions of the whole type as position maps, placed as lists. -/
noncomputable def extToList (lt : X → X → Prop) [Fintype X]
    (p : {pos : X → ℕ // Dense (Fintype.card X) pos ∧ ∀ a b, lt a b → pos a < pos b}) :
    ↥(exts lt univ) :=
  ⟨listUnder p.1 (Fintype.card X) p.2.1.2.1,
    mem_exts.2 (isExt_listUnder p.1 _ p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2)⟩

/-- A linear extension of the whole type, as a dense position map. -/
theorem pos_of_mem_exts {lt : X → X → Prop} [Std.Irrefl lt] [Fintype X] {w : List X}
    (h : w ∈ exts lt univ) :
    Dense (Fintype.card X) (posUnder w) ∧ ∀ a b, lt a b → posUnder w a < posUnder w b := by
  have h' := posUnder_isExt (mem_exts.1 h)
  rw [length_isExt (mem_exts.1 h)] at h'
  exact h'

/-- A linear extension as a position map. -/
def listToPos (lt : X → X → Prop) [Std.Irrefl lt] [Fintype X] (w : ↥(exts lt univ)) :
    {pos : X → ℕ // Dense (Fintype.card X) pos ∧ ∀ a b, lt a b → pos a < pos b} :=
  ⟨posUnder w.1, pos_of_mem_exts w.2⟩

open Classical in
/-- Extensions of the whole type as lists and as position maps. -/
noncomputable def extPosEquiv (lt : X → X → Prop) [Std.Irrefl lt] [Fintype X] :
    {pos : X → ℕ // Dense (Fintype.card X) pos ∧ ∀ a b, lt a b → pos a < pos b} ≃
      ↥(exts lt univ) where
  toFun := extToList lt
  invFun := listToPos lt
  left_inv p := Subtype.ext
    (posUnder_listUnder p.2.1.1 p.2.1.2.1 p.2.1.2.2)
  right_inv w := by
    have h := (listToPos lt w).2
    have hlen : w.1.length = Fintype.card X := length_isExt (mem_exts.1 w.2)
    exact Subtype.ext (listUnder_posUnder' w.1 (mem_exts.1 w.2).1 hlen h.1.2.1)

open Classical in
/-- The dense position maps respecting `lt` form a finite type, along the equivalence with the
linear extensions of `lt`. -/
noncomputable instance extPosFintype (lt : X → X → Prop) [Std.Irrefl lt] [Fintype X] :
    Fintype {pos : X → ℕ // Dense (Fintype.card X) pos ∧ ∀ a b, lt a b → pos a < pos b} :=
  Fintype.ofEquiv (↥(exts lt univ)) (extPosEquiv lt).symm

open Classical in
/-- The number of dense position maps respecting `lt` is the number of linear extensions. -/
theorem card_extPos (lt : X → X → Prop) [Std.Irrefl lt] [Fintype X] :
    Fintype.card {pos : X → ℕ // Dense (Fintype.card X) pos ∧ ∀ a b, lt a b → pos a < pos b} =
      extCount lt univ := by
  rw [extCount, Fintype.card_congr (extPosEquiv lt), Fintype.card_coe]

/-- The bumps of a list without repetitions are counted by the elements whose successor is
above them. -/
theorem bumps_eq_card_filter {lt : X → X → Prop} [Fintype X] [DecidableRel lt] {w : List X}
    (hw : w.Nodup) : bumps lt w = (bumpStarts lt w).card := by
  have hempty : ∀ u : List X, bumpStarts lt u = ∅ → (bumpStarts lt u).card = 0 := by
    intro u hu
    rw [hu, Finset.card_empty]
  induction w with
  | nil =>
    rw [bumps_nil]
    symm
    apply hempty
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp [bumpStarts] at hx
  | cons a l ih =>
    cases l with
    | nil =>
      have h1 : nextOf [a] a = none := by simp [nextOf]
      rw [bumps_singleton]
      symm
      apply hempty
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      simp only [bumpStarts, List.mem_toFinset, List.mem_singleton, mem_filter] at hx
      obtain ⟨rfl, y, hy, _⟩ := hx
      rw [h1] at hy
      exact absurd hy (by simp)
    | cons b l =>
      have hnd : (a :: b :: l).Nodup := hw
      have ha : a ∉ (b :: l) := (List.nodup_cons.1 hnd).1
      have hhead : nextOf (a :: b :: l) a = some b := by
        rw [nextOf_cons]; simp
      have hnext : ∀ x ∈ (b :: l).toFinset,
          nextOf (a :: b :: l) x = nextOf (b :: l) x := by
        intro x hx
        rw [nextOf_cons]
        by_cases hax : a = x
        · exact absurd (hax ▸ (List.mem_toFinset.1 hx)) ha
        · split_ifs
          rfl
      have hcard : ((b :: l).toFinset.filter fun x => ∃ y, nextOf (a :: b :: l) x = some y ∧
            lt x y) = (b :: l).toFinset.filter fun x => ∃ y, nextOf (b :: l) x = some y ∧ lt x y := by
        apply Finset.filter_congr
        intro x hx
        rw [hnext x hx]
      have ih' := ih ((List.nodup_cons.1 hnd).2)
      simp only [bumpStarts] at ih'
      have ha' : a ∉ (b :: l).toFinset := by simpa using ha
      rw [bumps_cons_cons]
      unfold bumpStarts
      rw [List.toFinset_cons, Finset.filter_insert]
      split_ifs
      · next h1 h2 =>
        have ha'' : a ∉ (b :: l).toFinset.filter
            (fun x => ∃ y, nextOf (b :: l) x = some y ∧ lt x y) :=
          fun hm => ha (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
        rw [hcard, Finset.card_insert_of_notMem ha'', ← ih']
        omega
      · next h1 h2 => exact absurd ⟨b, hhead, h1⟩ h2
      · next h1 h2 =>
        obtain ⟨y, hy, hay⟩ := h2
        rw [hhead] at hy
        injection hy with hy
        exact absurd ((by rw [← hy] at hay; exact hay) : lt a b) h1
      · next h1 h2 =>
        rw [hcard, ← ih']
        exact Nat.zero_add _

/-- The bumps of a linear extension of the whole type are the size of its bump set. -/
theorem bumps_eq_card {lt : X → X → Prop} [Fintype X] [DecidableRel lt] {w : List X}
    (hw : w.Nodup) (hmem : ∀ x, x ∈ w) : bumps lt w = (bumpSet lt (posUnder w)).card := by
  rw [bumps_eq_card_filter hw]
  refine Finset.card_bij' (fun x _ => x) (fun y _ => y) (fun x hx => ?_) (fun y hy => ?_)
    (fun x _ => rfl) (fun y _ => rfl)
  · simp only [bumpStarts, mem_filter, List.mem_toFinset] at hx
    obtain ⟨hxw, z, hz, hlt⟩ := hx
    simp only [bumpSet, mem_filter, mem_univ, true_and]
    exact ⟨z, ((nextOf_eq_some_iff hw).1 hz).2.2, hlt⟩
  · simp only [bumpSet, mem_filter, mem_univ, true_and] at hy
    obtain ⟨z, hzy, hR⟩ := hy
    simp only [bumpStarts, mem_filter, List.mem_toFinset]
    exact ⟨hmem _, z, (nextOf_eq_some_iff hw).2 ⟨hmem _, hmem _, hzy⟩, hR⟩

end Bridge

end HasseJump

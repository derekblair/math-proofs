import MathProofs.HasseJump.Contraction
import MathProofs.HasseJump.Glue
import MathProofs.HasseJump.Program

/-!
# The invariant of the programme's tables

A *realized* selection on the arcs `E` is a selection inside `E` with degrees at most one and a
labeling (`Real`). The *state* of a selection with a labeling on a bag `B` is its code (the
number of bag elements weakly below each bag element), and its selected bits (`stateOf`). A
table is *correct* for `E` on `B` if every entry is realized by a selection and a labeling whose
state is the entry's state (`Correct.real`), and every realized selection is covered by an entry
with its state and a value at least its weight (`Correct.cover`).

The bridge between the programme's positions and the elements: on a bag without repetitions the
code of a labeling counts itself (`cnt_codeL`), so it is one of the programme's codes
(`stateOf_mem_allStates`), and it orders the bag elements as the labeling does
(`codeL_mono`); the selected bits are the selected arcs (`inBits_getD`).
-/

namespace HasseJump

open Finset

section Correct

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ### Codes of labelings on bags -/

/-- The code of a labeling on a bag, by positions: for each element of the bag, the number of
bag elements weakly below it. -/
def codeL (B : List V) (lam : V → ℕ) : List ℕ := B.map fun x => (B.filter fun y => lam y ≤ lam x).length

/-- The selected incoming bits of a selection on a bag. -/
def inBits (S : V → V → Bool) (B : List V) : List Bool := B.map fun x => decide (∃ y, S y x = true)

/-- The selected outgoing bits of a selection on a bag. -/
def outBits (S : V → V → Bool) (B : List V) : List Bool := B.map fun x => decide (∃ y, S x y = true)

/-- The state of a selection with a labeling on a bag. -/
def stateOf (S : V → V → Bool) (B : List V) (lam : V → ℕ) : State :=
  ⟨codeL B lam, inBits S B, outBits S B⟩

omit [DecidableEq V] [Fintype V] in
theorem codeL_length (B : List V) (lam : V → ℕ) : (codeL B lam).length = B.length := List.length_map _

omit [DecidableEq V] in
theorem inBits_length (S : V → V → Bool) (B : List V) : (inBits S B).length = B.length := List.length_map _

omit [DecidableEq V] in
theorem outBits_length (S : V → V → Bool) (B : List V) : (outBits S B).length = B.length := List.length_map _

/-- Reading a mapped list at a position of the list. -/
theorem getD_map {α : Type*} [DecidableEq α] {β : Type*} {l : List α} (f : α → β) (d : β) {k : ℕ}
    (hk : k < l.length) : (l.map f).getD k d = f l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
    Option.getD_some]

theorem getD_map' {α : Type*} [DecidableEq α] {β : Type*} {l : List α} (f : α → β) (d : β) (k : ℕ) :
    (l.map f).getD k d = if h : k < l.length then f l[k] else d := by
  split
  · exact getD_map f d ‹_›
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map]; exact Nat.le_of_not_gt h),
      Option.getD_none]

/-- Two lists of the same length equal at every position are equal. -/
theorem ext_getD {α : Type*} {l l' : List α} (d : α) (h : l.length = l'.length)
    (hget : ∀ k < l.length, l.getD k d = l'.getD k d) : l = l' := by
  refine List.ext_getElem h fun k hk hk' => ?_
  have h1 := hget k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some] at h1
  exact h1

omit [Fintype V] in
/-- On a bag without repetitions, the code of a position is the number of bag elements weakly
below the element of the position. -/
theorem codeL_getD (B : List V) (lam : V → ℕ) {p : ℕ} (hp : p < B.length) :
    (codeL B lam).getD p 0 = (B.filter fun y => lam y ≤ lam B[p]).length :=
  getD_map _ _ hp

omit [Fintype V] in
theorem codeL_getD_lvl (B : List V) (lam : V → ℕ) (hb : B.Nodup) {p : ℕ} (hp : p < B.length) :
    (codeL B lam).getD p 0 = lvl B.toFinset lam (lam B[p]) := by
  rw [codeL_getD B lam hp]
  unfold lvl
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ hb), List.toFinset_filter]
  simp only [decide_eq_true_eq]

omit [DecidableEq V] [Fintype V] in
theorem codeL_le (B : List V) (lam : V → ℕ) {x : ℕ} (hx : x ∈ codeL B lam) : x ≤ B.length := by
  rw [codeL] at hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact List.length_filter_le _ _

/-- On a list without repetitions, counting the positions below `n` with a property is counting
omit [Fintype V] in
the elements of the first `n` with the property. -/
theorem nodup_take {α : Type*} [DecidableEq α] {l : List α} (n : ℕ) (h : l.Nodup) : (l.take n).Nodup := by
  rw [h.take_eq_filter_mem]
  exact List.Nodup.filter _ h

omit [Fintype V] in
theorem card_range_getD (B : List V) (hb : B.Nodup) {n : ℕ} (hn : n ≤ B.length) (d : V) (P : V → Bool) :
    ((Finset.range n).filter fun q => P (B.getD q d)).card = ((B.take n).filter P).length := by
  have htake : ((B.take n).filter P).Nodup := List.Nodup.filter P (nodup_take n hb)
  rw [← List.toFinset_card_of_nodup htake]
  refine Finset.card_bij (fun q _ => B.getD q d) ?_ ?_ ?_
  · intro q hq
    have hqn : q < n := (Finset.mem_range.1 (Finset.mem_filter.1 hq).1)
    have hql : q < (B.take n).length := by rw [List.length_take, min_eq_left hn]; exact hqn
    have heq : B.getD q d = (B.take n)[q] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt_of_lt_of_le hqn hn), Option.getD_some,
        List.getElem_take (h := hql)]
    have hmem : B.getD q d ∈ (B.take n).filter P := by
      rw [List.mem_filter]
      exact ⟨by rw [List.mem_iff_getElem?]; exact ⟨q, by rw [heq]; exact List.getElem?_eq_getElem hql⟩,
        (Finset.mem_filter.1 hq).2⟩
    exact List.mem_toFinset.2 hmem
  · intro q₁ hq₁ q₂ hq₂ heq
    have h₁ : q₁ < B.length := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_filter.1 hq₁).1) hn
    have h₂ : q₂ < B.length := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_filter.1 hq₂).1) hn
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some] at heq
    exact nodup_getElem?_inj hb h₁ h₂ (by rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, heq])
  · intro y hy
    have hy' := List.mem_toFinset.1 hy
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 (List.mem_filter.1 hy').1
    obtain ⟨hq', hqe⟩ := List.getElem?_eq_some_iff.1 hq
    have hqn : q < n := by rw [List.length_take, min_eq_left hn] at hq'; exact hq'
    refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 hqn, ?_⟩, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt_of_lt_of_le hqn hn), Option.getD_some,
        ← List.getElem_take (h := hq'), hqe]
      exact (List.mem_filter.1 hy').2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt_of_lt_of_le hqn hn), Option.getD_some,
        ← List.getElem_take (h := hq'), hqe]

omit [Fintype V] in
/-- The count of the code of a labeling below a position is the number of earlier elements
weakly below the element of the position. -/
theorem cnt_eq_card_cons (x : V) (B : List V) (hb : (x :: B).Nodup) {n : ℕ} (hn : n ≤ (x :: B).length)
    (lam : V → ℕ) {p : ℕ} (hp : p < n) :
    cnt (codeL (x :: B) lam) n p = (((x :: B).take n).filter fun y => lam y ≤ lam (x :: B)[p]).length := by
  have hpb : p < (x :: B).length := lt_of_lt_of_le hp hn
  have hget : ∀ q (hq : q < (x :: B).length), (x :: B).getD q x = (x :: B)[q] := fun q hq => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
  have hplem : ∀ q (hq : q < n), (codeL (x :: B) lam).getD q 0 = lvl (x :: B).toFinset lam (lam ((x :: B).getD q x)) := by
    intro q hq
    rw [codeL_getD_lvl (x :: B) lam hb (lt_of_lt_of_le hq hn), hget q (lt_of_lt_of_le hq hn)]
  have hplevel : ∀ y ∈ (x :: B).take n, (lam y ≤ lam (x :: B)[p]) ↔ lvl (x :: B).toFinset lam (lam y) ≤ lvl (x :: B).toFinset lam (lam (x :: B)[p]) := by
    intro y hy
    have hyB : y ∈ (x :: B) := List.take_subset n (x :: B) hy
    constructor
    · exact lvl_mono _ _
    · intro hc
      by_contra hcon
      have hlt : lam (x :: B)[p] < lam y := by omega
      have := lvl_lt_of_lt (x :: B).toFinset lam hlt ⟨y, (List.mem_toFinset).2 hyB, rfl⟩
      omega
  unfold cnt
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range), List.toFinset_filter,
    List.toFinset_range, ← card_range_getD (x :: B) hb hn x (fun y => decide (lam y ≤ lam (x :: B)[p]))]
  refine congrArg _ (Finset.filter_congr fun q hq => ?_)
  have hqn : q < n := Finset.mem_range.1 hq
  have hq' := hplem q hqn
  rw [hget q (lt_of_lt_of_le hqn hn)] at hq'
  rw [hq', codeL_getD_lvl (x :: B) lam hb hpb]
  simp only [decide_eq_true_eq]
  rw [hget q (lt_of_lt_of_le hqn hn)]
  refine (hplevel (x :: B)[q] ?_).symm
  have hm : q < ((x :: B).take n).length := by rw [List.length_take, min_eq_left hn]; exact hqn
  rw [← List.getElem_take (h := hm)]
  exact List.getElem_mem hm

omit [Fintype V] in
/-- The count of the code of a labeling below a position, on any bag. -/
theorem cnt_eq_card (B : List V) (hb : B.Nodup) {n : ℕ} (hn : n ≤ B.length) (lam : V → ℕ) {p : ℕ}
    (hp : p < n) : cnt (codeL B lam) n p = ((B.take n).filter fun y => lam y ≤ lam B[p]).length := by
  cases B with
  | nil =>
    have h0 : n = 0 := Nat.le_zero.1 hn
    omega
  | cons x B' => exact cnt_eq_card_cons x B' hb hn lam hp

omit [Fintype V] in
/-- The code of a labeling counts itself. -/
theorem cnt_codeL (B : List V) (lam : V → ℕ) (hb : B.Nodup) {p : ℕ} (hp : p < B.length) :
    cnt (codeL B lam) B.length p = (codeL B lam).getD p 0 := by
  rw [cnt_eq_card B hb le_rfl lam hp, List.take_length, codeL_getD B lam hp]

omit [Fintype V] in
/-- The count of the code of a labeling of a longer bag, below a position of the bag, is the
code of the labeling of the bag. -/
theorem cnt_codeL_append (B : List V) (c : V) (lam : V → ℕ) (hb : (B ++ [c]).Nodup) {p : ℕ}
    (hp : p < B.length) : cnt (codeL (B ++ [c]) lam) B.length p = (codeL B lam).getD p 0 := by
  have hn : B.length ≤ (B ++ [c]).length := by simp
  have h := cnt_eq_card (B := B ++ [c]) hb hn lam (show p < B.length from hp)
  rw [h, List.take_append, Nat.sub_self, List.take_length,
    List.take_zero, List.append_nil, show (B ++ [c])[p] = B[p] from List.getElem_append_left hp,
    codeL_getD B lam hp]

omit [Fintype V] in
/-- The code of a labeling is self-consistent. -/
theorem selfCons_codeL (B : List V) (lam : V → ℕ) (hb : B.Nodup) : selfCons B.length (codeL B lam) = true := by
  unfold selfCons
  refine List.all_eq_true.2 fun p hp => ?_
  rw [List.mem_range] at hp
  exact decide_eq_true ((cnt_codeL B lam hb hp).symm)

omit [Fintype V] in
/-- The code of a labeling is one of the programme's codes. -/
theorem codeL_mem_allCodes (B : List V) (lam : V → ℕ) (hb : B.Nodup) : codeL B lam ∈ allCodes B.length := by
  refine (mem_allCodes _ _).2 ⟨?_, selfCons_codeL B lam hb⟩
  refine (mem_vecs _ _ _).2 ⟨codeL_length B lam, fun x hx => ?_⟩
  have := codeL_le B lam hx
  omega

theorem bits_mem_bitVecs (l : List Bool) (h : l.length = b) : l ∈ bitVecs b := (mem_bitVecs b l).2 h

/-- The state of a selection with a labeling on a bag is one of the programme's states. -/
theorem stateOf_mem_allStates (S : V → V → Bool) (B : List V) (lam : V → ℕ) (hb : B.Nodup) :
    stateOf S B lam ∈ allStates B.length :=
  (mem_allStates _ _).2 ⟨codeL_mem_allCodes B lam hb, bits_mem_bitVecs _ (inBits_length S B),
    bits_mem_bitVecs _ (outBits_length S B)⟩

/-- The selected incoming bit of a bag element. -/
theorem inBits_getD (S : V → V → Bool) (B : List V) {x : V} (hx : x ∈ B) :
    (inBits S B).getD (B.idxOf x) false = decide (∃ y, S y x = true) := by
  have h := idxOf_lt_length hx
  rw [inBits, getD_map _ _ h, List.getElem_idxOf h]

/-- The selected outgoing bit of a bag element. -/
theorem outBits_getD (S : V → V → Bool) (B : List V) {x : V} (hx : x ∈ B) :
    (outBits S B).getD (B.idxOf x) false = decide (∃ y, S x y = true) := by
  have h := idxOf_lt_length hx
  rw [outBits, getD_map _ _ h, List.getElem_idxOf h]

omit [Fintype V] in
/-- The code of a labeling orders the bag elements as the labeling does. -/
theorem codeL_mono (B : List V) (lam : V → ℕ) (hb : B.Nodup) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ((codeL B lam).getD (B.idxOf x) 0 ≤ (codeL B lam).getD (B.idxOf y) 0 ↔ lam x ≤ lam y) ∧
      ((codeL B lam).getD (B.idxOf x) 0 = (codeL B lam).getD (B.idxOf y) 0 ↔ lam x = lam y) := by
  have heq : ∀ z : V, z ∈ B → (codeL B lam).getD (B.idxOf z) 0 = lvl B.toFinset lam (lam z) := by
    intro z hz
    have h := idxOf_lt_length hz
    rw [codeL_getD_lvl B lam hb h, List.getElem_idxOf h]
  rw [heq x hx, heq y hy]
  have hxm : x ∈ B.toFinset := (List.mem_toFinset).2 hx
  have hym : y ∈ B.toFinset := (List.mem_toFinset).2 hy
  refine ⟨⟨?_, fun h => lvl_mono _ _ h⟩, ⟨?_, fun h => congrArg _ h⟩⟩
  · intro hc
    by_contra hcon
    have hlt : lam y < lam x := by omega
    have := lvl_lt_of_lt B.toFinset lam hlt ⟨x, hxm, rfl⟩
    omega
  · intro hc
    by_contra hcon
    rcases lt_trichotomy (lam x) (lam y) with h | h | h
    · have := lvl_lt_of_lt B.toFinset lam h ⟨y, hym, rfl⟩
      omega
    · exact hcon h
    · have := lvl_lt_of_lt B.toFinset lam h ⟨x, hxm, rfl⟩
      omega

/-! ### Bits -/

/-- Set the bit at a position. -/
def setBit (l : List Bool) (k : ℕ) : List Bool :=
  (List.range l.length).map fun j => if j = k then true else l.getD j false

theorem setBit_length (l : List Bool) (k : ℕ) : (setBit l k).length = l.length := by
  simp [setBit]

theorem setBit_getD (l : List Bool) (k p : ℕ) (hp : p < l.length) :
    (setBit l k).getD p false = if p = k then true else l.getD p false := by
  rw [setBit, getD_map _ _ (by simpa using hp), List.getElem_range (by simpa using hp)]

theorem clearBit_length (l : List Bool) (k : ℕ) : (clearBit l k).length = l.length := by
  simp [clearBit]

theorem clearBit_getD (l : List Bool) (k p : ℕ) (hp : p < l.length) :
    (clearBit l k).getD p false = if p = k then false else l.getD p false := by
  rw [clearBit, getD_map _ _ (by simpa using hp), List.getElem_range (by simpa using hp)]

theorem zipOr_length (l l' : List Bool) : (zipOr l l').length = l.length := by
  simp [zipOr]

theorem zipOr_getD (l l' : List Bool) {k : ℕ} (hk : k < l.length) :
    (zipOr l l').getD k false = (l.getD k false || l'.getD k false) := by
  rw [zipOr, getD_map _ _ (by simpa using hk), List.getElem_range (by simpa using hk)]

/-- The union of two selections has the union of its bits. -/
theorem zipOr_map {α : Type*} [DecidableEq α] (l : List α) (f g : α → Bool) :
    zipOr (l.map f) (l.map g) = l.map fun x => f x || g x := by
  refine ext_getD false (by simp [zipOr_length]) fun k hk => ?_
  rw [zipOr_length, List.length_map] at hk
  rw [zipOr_getD _ _ (by rw [List.length_map]; exact hk), getD_map f false hk, getD_map g false hk,
    getD_map _ false hk]

/-! ### Realized selections and correct tables -/

/-- A realized selection: inside `E`, with degrees at most one, and a labeling. -/
def Real (E S : V → V → Bool) (lam : V → ℕ) : Prop :=
  (∀ x y, S x y = true → E x y = true) ∧ OutOk S ∧ InOk S ∧ LabelOk E S lam

/-- A table is correct for the arcs `E` on the bag `B` when every entry is realized by a
selection with a labeling of that state, and every realized selection is covered by an entry
of its state with a value at least its weight. This is the invariant of the programme's tables.
That `init`, `forgetTab`, `join` and `arcStep` preserve it is proved in
`MathProofs.HasseJump.Steps`; that the programme computes the greatest number of bumps on a
schedule of an elimination forest is proved in `MathProofs.HasseJump.Run`. -/
structure Correct (wt : V × V → ℕ) (E : V → V → Bool) (B : List V) (T : Table) : Prop where
  real : ∀ e ∈ T, ∃ S lam, Real E S lam ∧ e.2 ≤ selectionWeight wt S ∧ e.1 = stateOf S B lam
  cover : ∀ S lam, Real E S lam → ∃ w, (stateOf S B lam, w) ∈ T ∧ selectionWeight wt S ≤ w

/-- A bag element with a selected arc leaving it has its outgoing bit. -/
theorem outBits_true {S : V → V → Bool} {B : List V} {x y : V} (hx : x ∈ B) (hxy : S x y = true) :
    (outBits S B).getD (B.idxOf x) false = true := by
  rw [outBits_getD S B hx]
  exact decide_eq_true ⟨y, hxy⟩

/-- A bag element with a selected arc entering it has its incoming bit. -/
theorem inBits_true {S : V → V → Bool} {B : List V} {x y : V} (hx : x ∈ B) (hxy : S y x = true) :
    (inBits S B).getD (B.idxOf x) false = true := by
  rw [inBits_getD S B hx]
  exact decide_eq_true ⟨y, hxy⟩

/-- A bag element whose incoming bit is false has no selected arc entering it. -/
theorem inBits_false {S : V → V → Bool} {B : List V} {x : V} (hx : x ∈ B)
    (h : (inBits S B).getD (B.idxOf x) false = false) : ∀ y, S y x = false := by
  intro y
  cases hs : S y x with
  | false => rfl
  | true =>
    rw [inBits_true hx hs] at h
    exact Bool.noConfusion h

/-- A bag element whose outgoing bit is false has no selected arc leaving it. -/
theorem outBits_false {S : V → V → Bool} {B : List V} {x : V} (hx : x ∈ B)
    (h : (outBits S B).getD (B.idxOf x) false = false) : ∀ y, S x y = false := by
  intro y
  cases hs : S x y with
  | false => rfl
  | true =>
    rw [outBits_true hx hs] at h
    exact Bool.noConfusion h

/-- Compatible states have the same code. -/
theorem compat_eqN {s₁ s₂ : State} (h : compat s₁ s₂ = true) : s₁.g = s₂.g := by
  simp only [compat, Bool.and_eq_true, eqN_iff] at h
  exact h.1

/-- At every position of the first state, a compatible pair does not use a slot twice. -/
theorem compat_no_double {s₁ s₂ : State} (h : compat s₁ s₂ = true) {k : ℕ} (hk : k < s₁.ib.length) :
    ¬((s₁.ib.getD k false = true) ∧ (s₂.ib.getD k false = true)) ∧
      ¬((s₁.ob.getD k false = true) ∧ (s₂.ob.getD k false = true)) := by
  simp only [compat, Bool.and_eq_true, eqN_iff] at h
  obtain ⟨-, h2⟩ := h
  have h3 := List.all_eq_true.1 h2 k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
  obtain ⟨h3, h4⟩ := h3
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at h3
    exact Bool.noConfusion h3
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at h4
    exact Bool.noConfusion h4

end Correct


end HasseJump

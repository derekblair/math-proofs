import Mathproofs.Combinatorics.TernaryTokushigeJointBlocks
import Mathproofs.Combinatorics.TernaryTokushigeJointEnv
import Mathproofs.Combinatorics.TernaryTokushige7BankFacts

/-!
# Hybrid joint-colour certificates for Tokushige's problem (`k = 7`)

For a block shape whose eleven one-colour window bounds sum to at least a third of the mass, we
bound the `split` narrow windows (`r < split`) by exact two-colour joint distributions and the
remaining wide windows (`r ≥ split`) by three times the one-colour bounds of `PackedWindows`.

The narrow-window bounds are verified in the kernel via adjoint upper envelopes and
branch-and-bound (`TokushigeJointEnv`), combined with `C₃` cyclic shift symmetry on the centre
word for the first block (`JointBankC3For`). `statement7_of_joint_cert` turns a checked
certificate into Tokushige's statement for every centre sequence whose coalesced types have
that block shape.
-/

namespace TokushigeJointCheck

open TernaryCover TernaryContingency TernaryNumericRows PackedConv PackedCoeff BlockDist
open BlockProduct PackedWindows TokushigeProblem TokushigeProduct TokushigeBlocks OneCenterBudget
open TokushigeJoint TokushigeJointBlocks TokushigeJointEnv Tokushige7
open ExactPairConvolution (weighted weighted_congr)

/-- The bit width of the base `2 ^ jointW` in which the joint distributions are packed. Every
coefficient of a product is at most its mass, below `2 ^ 20`, so every envelope entry and
convolution product stays below `2 ^ 23 < 2 ^ jointW`. -/
def jointW : Nat := 24

/-- The base of the joint packing. -/
def JB : Nat := 2 ^ jointW

theorem jointW_pos : 1 ≤ jointW := by decide

theorem JB_gt : 11 < JB := by decide

/-- One bad predicate for each later centre, covering all three colours. -/
def badPredsTotal (k : Nat) (ctr : Nat → Word) (L : Nat) : List (Word → Bool) :=
  (List.range L).map fun r w => badWord k (r + 4) (vOf ctr (r + 3)) w

/-- **Existence by joint-colour counting.** The sum of the bounds has no factor of three. -/
theorem exists_good_word_total_of (k : Nat) (ctr : Nat → Word)
    (hl : ∀ j, (ctr j).length = 3 * k + 1) (P : Word → Bool)
    (hfirst : ∀ w : Word, w.length = 3 * k + 1 → P w = true → ∀ j, j < 3 → ∀ d : Digit,
      goodColor k (j + 1) (agreeW (shiftWord d (vOf ctr j)) w) = true)
    (bounds : List Nat) (hlen : 2 * k ≤ bounds.length + 3)
    (hbad : ∀ r, r < bounds.length →
      count (fun w => P w && badWord k (r + 4) (vOf ctr (r + 3)) w)
        (words (3 * k + 1)) ≤ bounds.getD r 0)
    (hsum : bounds.sum < count P (words (3 * k + 1))) :
    ∃ w : Word, w.length = 3 * k + 1 ∧
      ∀ j, j < 3 * k + 1 → good k (j + 1) (wordCounts (differenceWord (ctr j) w)) = true := by
  have hv : ∀ j, (vOf ctr j).length = 3 * k + 1 := fun j =>
    (differences_length _ _ ((hl 0).trans (hl j).symm)).trans (hl 0)
  let fs := badPredsTotal k ctr bounds.length
  have hcount : count (fun w => P w && over fs w) (words (3 * k + 1)) <
      count P (words (3 * k + 1)) := by
    have hle := count_and_over_le (words (3 * k + 1)) P fs
    have hfs : (fs.map fun f => count (fun x => P x && f x) (words (3 * k + 1))).sum ≤
        bounds.sum := by
      rw [← sum_range_getD bounds]
      simp only [fs, badPredsTotal, List.map_map]
      apply sum_map_le
      intro r hr
      exact hbad r (List.mem_range.mp hr)
    calc
      count (fun w => P w && over fs w) (words (3 * k + 1)) ≤
          (fs.map fun f => count (fun x => P x && f x) (words (3 * k + 1))).sum := hle
      _ ≤ bounds.sum := hfs
      _ < count P (words (3 * k + 1)) := hsum
  obtain ⟨w', hw'mem, hP, hover⟩ := exists_of_count_lt P (over fs) _ hcount
  have hw' : w'.length = 3 * k + 1 := (mem_words_iff_length w' _).mp hw'mem
  refine ⟨restoreWord (ctr 0) w', by rw [restore_length _ _ ((hl 0).trans hw'.symm), hl], ?_⟩
  intro j hj
  rw [differences_restore (ctr 0) (ctr j) w' ((hl 0).trans (hl j).symm) ((hl 0).trans hw'.symm)]
  have hvj : (vOf ctr j).length = w'.length := (hv j).trans hw'.symm
  suffices hd : ∀ d : Digit,
      goodColor k (j + 1) (agreeW (shiftWord d (vOf ctr j)) w') = true by
    rw [show differenceWord (ctr 0) (ctr j) = vOf ctr j from rfl]
    unfold good wordCounts
    rw [tally_differenceWord .a _ _ hvj, tally_differenceWord .b _ _ hvj,
      tally_differenceWord .c _ _ hvj, hd .a, hd .b, hd .c]
    rfl
  intro d
  by_cases hj3 : j < 3
  · exact hfirst w' hw' hP j hj3 d
  · by_cases hjk : j + 1 ≤ 2 * k
    · have hr : j - 3 < bounds.length := by omega
      have hjr : j - 3 + 3 = j := by omega
      have hjr4 : j - 3 + 4 = j + 1 := by omega
      have hmem : (fun w => badWord k (j + 1) (vOf ctr j) w) ∈ fs := by
        simp only [fs, badPredsTotal, List.mem_map, List.mem_range]
        exact ⟨j - 3, hr, by rw [hjr, hjr4]⟩
      have hf : badWord k (j + 1) (vOf ctr j) w' = false := by
        simp only [over, List.any_eq_false] at hover
        simpa only [Bool.not_eq_true] using hover _ hmem
      have hg : good k (j + 1) (wordCounts (differenceWord (vOf ctr j) w')) = true := by
        simpa [badWord] using hf
      unfold good at hg
      simp only [Bool.and_eq_true] at hg
      cases d
      · rw [← tally_differenceWord .a _ _ hvj]
        exact hg.1.1
      · rw [← tally_differenceWord .b _ _ hvj]
        exact hg.1.2
      · rw [← tally_differenceWord .c _ _ hvj]
        exact hg.2
    · apply goodColor_late k (j + 1) _ (by omega)
      have := agreeW_le (shiftWord d (vOf ctr j)) w'
      rw [shiftWord_length, hv] at this
      exact this

/-- Products of bank elements are closed under permuting the banks. -/
theorem mem_prods_perm {banks other : List (List Nat)} (h : banks.Perm other) {q : Nat}
    (hq : q ∈ prods banks) : q ∈ prods other := by
  induction h generalizing q with
  | nil => exact hq
  | cons x h ih =>
    rcases List.mem_flatMap.mp hq with ⟨u, hu, hq⟩
    rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
    exact List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, ih hv, rfl⟩⟩
  | swap x y l =>
    rcases List.mem_flatMap.mp hq with ⟨u, hu, hq⟩
    rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
    rcases List.mem_flatMap.mp hv with ⟨z, hz, hv⟩
    rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
    have hm : u * w ∈ prods (y :: l) :=
      List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨w, hw, rfl⟩⟩
    exact List.mem_flatMap.mpr ⟨z, hz, List.mem_map.mpr ⟨u * w, hm, by
      simp [Nat.mul_left_comm]⟩⟩
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ (ih₁ hq)

/-! ## Joint banks and `C₃` shift-orbit banks -/

/-- Cyclic shift of a colour-count triple matching `shiftWord δ`. -/
def shiftCounts : Digit → ColorCounts → ColorCounts
  | .a, (a, b, c) => (a, b, c)
  | .b, (a, b, c) => (c, a, b)
  | .c, (a, b, c) => (b, c, a)

theorem mem_simplex_shiftCounts (δ : Digit) {s : Nat} {h : ColorCounts} (hh : h ∈ simplex s) :
    shiftCounts δ h ∈ simplex s := by
  rcases h with ⟨a, b, c⟩
  have hs := (mem_simplex _ _ _ _).mp hh
  cases δ <;> simp only [shiftCounts, mem_simplex] <;> omega

/-- Kernel check for one row of joint centre histograms. -/
def jointBankRowOK (B : Nat) (m : ColorCounts) (bank : List Nat) (a : Nat) : Bool :=
  (List.range (m.1 + m.2.1 + m.2.2 - a + 1)).all fun b =>
    bank.contains (jointP B m (a, b, m.1 + m.2.1 + m.2.2 - a - b))

/-- All rows for one balanced orientation. -/
def jointBankPartOK (B : Nat) (bankOf : Nat → List Nat) (s i : Nat) : Bool :=
  match (balancedOf s)[i]? with
  | some m => (List.range (s + 1)).all (jointBankRowOK B m (bankOf s))
  | none => true

/-- A joint bank contains the packed joint distribution of every balanced orientation against
every centre histogram of its size. -/
def JointBankFor (B : Nat) (bankOf : Nat → List Nat) (s : Nat) : Prop :=
  ∀ m ∈ balancedOf s, ∀ h ∈ simplex s, jointP B m h ∈ bankOf s

theorem jointBankFor_of_checks (B : Nat) (bankOf : Nat → List Nat) (s : Nat)
    (h0 : jointBankPartOK B bankOf s 0 = true) (h1 : jointBankPartOK B bankOf s 1 = true)
    (h2 : jointBankPartOK B bankOf s 2 = true) : JointBankFor B bankOf s := by
  intro m hm h hh
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  have hi3 : i < 3 := Nat.lt_of_lt_of_le hi (balancedOf_length s)
  have hpart : jointBankPartOK B bankOf s i = true := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption
  have hget' : (balancedOf s)[i]? = some m := by rw [List.getElem?_eq_getElem hi, hget]
  simp only [jointBankPartOK, hget', List.all_eq_true, List.mem_range] at hpart
  have htot := total_of_mem_balancedOf hm
  rcases h with ⟨a, b, c⟩
  have hs := (mem_simplex _ _ _ _).mp hh
  have hrow := hpart a (by omega)
  have hb := List.all_eq_true.mp hrow b (List.mem_range.mpr (by omega))
  rw [show m.1 + m.2.1 + m.2.2 - a - b = c by omega] at hb
  exact List.elem_iff.mp hb

/-- Kernel check for one row of `C₃` shift representatives: for every centre histogram `h`,
at least one cyclic shift `shiftCounts δ h` lands in `bankC3`. -/
def jointBankC3RowOK (B : Nat) (m : ColorCounts) (bankC3 : List Nat) (a : Nat) : Bool :=
  (List.range (m.1 + m.2.1 + m.2.2 - a + 1)).all fun b =>
    let c := m.1 + m.2.1 + m.2.2 - a - b
    bankC3.contains (jointP B m (a, b, c)) ||
    bankC3.contains (jointP B m (c, a, b)) ||
    bankC3.contains (jointP B m (b, c, a))

/-- All rows for one balanced orientation in the `C₃` orbit bank. -/
def jointBankC3PartOK (B : Nat) (bankC3 : Nat → List Nat) (s i : Nat) : Bool :=
  match (balancedOf s)[i]? with
  | some m => (List.range (s + 1)).all (jointBankC3RowOK B m (bankC3 s))
  | none => true

/-- A `C₃` orbit bank contains at least one cyclic shift of every balanced joint distribution. -/
def JointBankC3For (B : Nat) (bankC3 : Nat → List Nat) (s : Nat) : Prop :=
  ∀ m ∈ balancedOf s, ∀ h ∈ simplex s, ∃ δ : Digit, jointP B m (shiftCounts δ h) ∈ bankC3 s

theorem jointBankC3For_of_checks (B : Nat) (bankC3 : Nat → List Nat) (s : Nat)
    (h0 : jointBankC3PartOK B bankC3 s 0 = true) (h1 : jointBankC3PartOK B bankC3 s 1 = true)
    (h2 : jointBankC3PartOK B bankC3 s 2 = true) : JointBankC3For B bankC3 s := by
  intro m hm h hh
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  have hi3 : i < 3 := Nat.lt_of_lt_of_le hi (balancedOf_length s)
  have hpart : jointBankC3PartOK B bankC3 s i = true := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption
  have hget' : (balancedOf s)[i]? = some m := by rw [List.getElem?_eq_getElem hi, hget]
  simp only [jointBankC3PartOK, hget', List.all_eq_true, List.mem_range] at hpart
  have htot := total_of_mem_balancedOf hm
  rcases h with ⟨a, b, c⟩
  have hs := (mem_simplex _ _ _ _).mp hh
  have hrow := hpart a (by omega)
  have hb := List.all_eq_true.mp hrow b (List.mem_range.mpr (by omega))
  rw [show m.1 + m.2.1 + m.2.2 - a - b = c by omega] at hb
  simp only [Bool.or_eq_true, List.elem_iff] at hb
  rcases hb with (ha | hbb) | hc
  · exact ⟨.a, ha⟩
  · exact ⟨.b, hbb⟩
  · exact ⟨.c, hc⟩

/-- Complete bank facts for size `s`: full membership, `C₃` orbit membership, and packed validity
of every member of both banks. -/
structure JointBankAllFacts (B : Nat) (bankC3 bankOf : Nat → List Nat) (s : Nat) : Prop where
  mem : JointBankFor B bankOf s
  c3 : JointBankC3For B bankC3 s
  valid : JointBankValid B (24 * s) (tauOf s) (bankOf s)
  validC3 : JointBankValid B (24 * s) (tauOf s) (bankC3 s)

/-! ## `C₃` shift invariance of `badWord` and block histograms -/

theorem diff_addDigit (x y δ : Digit) :
    diff (addDigit x δ) y = addDigit (diff x y) (negDigit δ) := by
  cases x <;> cases y <;> cases δ <;> rfl

theorem shiftWord_cons (δ x : Digit) (xs : Word) :
    shiftWord δ (x :: xs) = addDigit x δ :: shiftWord δ xs := rfl

theorem differenceWord_shiftWord (δ : Digit) : ∀ (e w : Word),
    differenceWord (shiftWord δ e) w = shiftWord (negDigit δ) (differenceWord e w)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    rw [shiftWord_cons, differenceWord, differenceWord, shiftWord_cons, diff_addDigit,
      differenceWord_shiftWord δ xs ys]

theorem tally_shiftWord_b (u : Word) :
    tally .a (shiftWord .b u) = tally .c u ∧
    tally .b (shiftWord .b u) = tally .a u ∧
    tally .c (shiftWord .b u) = tally .b u := by
  induction u with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    have e (d : Digit) (v : Word) (y : Digit) : tally d (y :: v) = bit (decide (y = d)) + tally d v := rfl
    rw [shiftWord_cons, e, e, e, e, e, e, ih.1, ih.2.1, ih.2.2]
    cases x <;> exact ⟨rfl, rfl, rfl⟩

theorem tally_shiftWord_c (u : Word) :
    tally .a (shiftWord .c u) = tally .b u ∧
    tally .b (shiftWord .c u) = tally .c u ∧
    tally .c (shiftWord .c u) = tally .a u := by
  induction u with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    have e (d : Digit) (v : Word) (y : Digit) : tally d (y :: v) = bit (decide (y = d)) + tally d v := rfl
    rw [shiftWord_cons, e, e, e, e, e, e, ih.1, ih.2.1, ih.2.2]
    cases x <;> exact ⟨rfl, rfl, rfl⟩

theorem wordCounts_shiftWord (δ : Digit) (u : Word) :
    wordCounts (shiftWord δ u) = shiftCounts δ (wordCounts u) := by
  unfold wordCounts
  cases δ with
  | a => rw [shiftWord_a]; rfl
  | b =>
    have h := tally_shiftWord_b u
    simp only [shiftCounts, h.1, h.2.1, h.2.2]
  | c =>
    have h := tally_shiftWord_c u
    simp only [shiftCounts, h.1, h.2.1, h.2.2]

theorem good_shiftCounts (k i : Nat) (δ : Digit) (c : ColorCounts) :
    good k i (shiftCounts δ c) = good k i c := by
  rcases c with ⟨a, b, d⟩
  unfold good shiftCounts
  cases δ
  · rfl
  · cases goodColor k i a <;> cases goodColor k i b <;> cases goodColor k i d <;> rfl
  · cases goodColor k i a <;> cases goodColor k i b <;> cases goodColor k i d <;> rfl

theorem badWord_shiftWord (k i : Nat) (δ : Digit) (e w : Word) :
    badWord k i (shiftWord δ e) w = badWord k i e w := by
  unfold badWord
  rw [differenceWord_shiftWord, wordCounts_shiftWord, good_shiftCounts]

theorem cols_shiftWord (δ : Digit) : ∀ (v2 v3 e : Word),
    cols v2 v3 (shiftWord δ e) = (cols v2 v3 e).map fun q => (q.1, addDigit q.2 δ)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | y :: ys, z :: zs, x :: xs => by
    rw [shiftWord_cons, cols, cols, List.map_cons, cols_shiftWord δ ys zs xs]

theorem blockCols_shift (β : Fin 9 → Fin 9) (δ : Digit) (cs : List (Fin 9 × Digit)) :
    blockCols β (cs.map fun q => (q.1, addDigit q.2 δ)) =
      (blockCols β cs).map fun q => (q.1, addDigit q.2 δ) := by
  simp [blockCols, List.map_map]

theorem esub_shift {κ : Type} [DecidableEq κ] (b : κ) (δ : Digit) :
    ∀ (cs : List (κ × Digit)),
      esub b (cs.map fun q => (q.1, addDigit q.2 δ)) = shiftWord δ (esub b cs)
  | [] => rfl
  | (k, x) :: cs => by
    simp only [List.map_cons, esub]
    split
    · simp only [shiftWord, List.map_cons, esub_shift b δ cs]
    · exact esub_shift b δ cs

theorem wordCounts_esub_blocks_shift (β : Fin 9 → Fin 9) (δ : Digit) (v2 v3 e : Word) (b : Fin 9) :
    wordCounts (esub b (blockCols β (cols v2 v3 (shiftWord δ e)))) =
      shiftCounts δ (wordCounts (esub b (blockCols β (cols v2 v3 e)))) := by
  rw [cols_shiftWord, blockCols_shift, esub_shift, wordCounts_shiftWord]

/-! ## Hybrid joint certificates with adjoint envelopes -/

/-- A hybrid joint-colour certificate for one block shape: the sorted block sizes, the size
`headSize` of the block placed first under `C₃` shift symmetry, the remaining equal-size groups
`tailGroups`, the number `split` of narrow windows bounded jointly, their bounds, and the
one-colour certificate whose window bounds cover the remaining wide windows. -/
structure JointCert where
  shape : List Nat
  headSize : Nat
  tailGroups : List (Nat × Nat)
  split : Nat
  bounds : List Nat
  marg : Cert

/-- The mass of the balanced product set. -/
def JointCert.mass (c : JointCert) : Nat := (c.shape.map tauOf).prod

/-- The block sizes in the certificate's branching order (`headSize` followed by `tailGroups`). -/
def JointCert.blockSizes (c : JointCert) : List Nat :=
  c.headSize :: (c.tailGroups.flatMap fun (s, count) => List.replicate count s)

/-- The grouped banks: one `C₃`-reduced bank for `headSize`, followed by the full banks for
`tailGroups`. -/
def JointCert.groupsOf (bankC3 bankOf : Nat → List Nat) (c : JointCert) : JointGroups :=
  (1, bankC3 c.headSize) :: c.tailGroups.map fun (s, count) => (count, bankOf s)

/-- Boolean permutation check for lists of block sizes in `0..10`. -/
def permCountsOK (xs ys : List Nat) : Bool :=
  xs.all (fun x => decide (x ≤ 10)) && ys.all (fun y => decide (y ≤ 10)) &&
    (List.range 11).all fun s => decide (xs.count s = ys.count s)

theorem perm_of_permCountsOK {xs ys : List Nat} (h : permCountsOK xs ys = true) :
    xs.Perm ys := by
  simp only [permCountsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨hxs, hys⟩, hcnt⟩ := h
  rw [List.perm_iff_count]
  intro a
  by_cases ha : a < 11
  · exact hcnt a ha
  · have h1 : a ∉ xs := fun hm => by have := hxs a hm; omega
    have h2 : a ∉ ys := fun hm => by have := hys a hm; omega
    rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]

/-- Expand a multiplicity into `(isNew, size)` pairs. -/
def groupLevelsB : Nat → Nat → List (Bool × Nat)
  | 0, _ => []
  | count + 1, s => (true, s) :: List.replicate count (false, s)

/-- The flat `(isNew, size)` sequence for `(headSize, tailGroups)`. -/
def groupSizes (headSize : Nat) (tailGroups : List (Nat × Nat)) : List (Bool × Nat) :=
  (true, headSize) :: tailGroups.flatMap fun (s, count) => groupLevelsB count s

/-- Product of block masses of the remaining items. -/
def suffixMass : List (Bool × Nat) → Nat
  | [] => 1
  | (_, s) :: rest => tauOf s * suffixMass rest

/-- Construct the `EnvLevel` list from the flat `(isNew, size)` list and the intermediate
reversed envelopes `envs` (`[R_1, …, R_{m-1}]`), terminating at `Rfinal`. -/
def mkEnvLevelsGo (bankC3 bankOf : Nat → List Nat) (useC3 : Bool) (Rfinal : Nat) :
    List (Bool × Nat) → List Nat → Nat → List EnvLevel
  | [], _, _ => []
  | [(isNew, s)], _, pref =>
    [⟨isNew, 24 * s, tauOf s, if useC3 then bankC3 s else bankOf s, Rfinal, pref + 24 * s, 1⟩]
  | (isNew, s) :: rest, envs, pref =>
    let Rnext := envs.getD 0 0
    let prefNext := pref + 24 * s
    ⟨isNew, 24 * s, tauOf s, if useC3 then bankC3 s else bankOf s, Rnext, prefNext, suffixMass rest⟩ ::
      mkEnvLevelsGo bankC3 bankOf false Rfinal rest (envs.drop 1) prefNext

/-- Construct the `EnvLevel` list for a certificate and one window's envelopes. -/
def mkEnvLevels (bankC3 bankOf : Nat → List Nat) (headSize : Nat) (tailGroups : List (Nat × Nat))
    (envs : List Nat) (Rfinal : Nat) : List EnvLevel :=
  mkEnvLevelsGo bankC3 bankOf true Rfinal (groupSizes headSize tailGroups) envs 0

theorem map_toLevel_mkEnvLevelsGo_false (bankC3 bankOf : Nat → List Nat) (Rfinal : Nat) :
    ∀ (items : List (Bool × Nat)) (envs : List Nat) (pref : Nat),
      (mkEnvLevelsGo bankC3 bankOf false Rfinal items envs pref).map EnvLevel.toLevel =
        items.map fun p => (p.1, bankOf p.2)
  | [], _, _ => rfl
  | [(_, _)], _, _ => rfl
  | (_, _) :: x :: xs, envs, pref => by
    simp only [mkEnvLevelsGo, List.map_cons, EnvLevel.toLevel, Bool.false_eq_true, ite_false]
    congr 1
    exact map_toLevel_mkEnvLevelsGo_false bankC3 bankOf Rfinal (x :: xs) (envs.drop 1) _

theorem map_groupLevelsB (bankOf : Nat → List Nat) (count s : Nat) :
    (groupLevelsB count s).map (fun p => (p.1, bankOf p.2)) = groupLevels count (bankOf s) := by
  cases count with
  | zero => rfl
  | succ count =>
    simp only [groupLevelsB, groupLevels, List.map_cons, List.map_replicate]

theorem map_flatMap_groupLevelsB (bankOf : Nat → List Nat) :
    ∀ (gs : List (Nat × Nat)),
      (gs.flatMap fun (s, count) => groupLevelsB count s).map (fun p => (p.1, bankOf p.2)) =
        levelsOf (gs.map fun (s, count) => (count, bankOf s))
  | [] => rfl
  | (s, count) :: gs => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, levelsOf,
      map_groupLevelsB, map_flatMap_groupLevelsB bankOf gs]

theorem mkEnvLevels_toLevel (bankC3 bankOf : Nat → List Nat) (headSize : Nat)
    (tailGroups : List (Nat × Nat)) (envs : List Nat) (Rfinal : Nat) :
    (mkEnvLevels bankC3 bankOf headSize tailGroups envs Rfinal).map EnvLevel.toLevel =
      levelsOf ((1, bankC3 headSize) :: tailGroups.map fun (s, count) => (count, bankOf s)) := by
  unfold mkEnvLevels groupSizes
  cases htail : tailGroups.flatMap (fun (s, count) => groupLevelsB count s) with
  | nil =>
    simp only [mkEnvLevelsGo, List.map_cons, List.map_nil, EnvLevel.toLevel, ite_true,
      levelsOf, groupLevels, List.replicate_zero, List.cons_append, List.nil_append]
    rw [← map_flatMap_groupLevelsB bankOf tailGroups, htail]
    rfl
  | cons x xs =>
    simp only [mkEnvLevelsGo, List.map_cons, EnvLevel.toLevel, ite_true,
      map_toLevel_mkEnvLevelsGo_false, levelsOf, groupLevels, List.replicate_zero,
      List.cons_append, List.nil_append]
    congr 1
    rw [← map_flatMap_groupLevelsB bankOf tailGroups, htail]
    rfl

theorem mem_groupLevelsB_snd {count s : Nat} {p : Bool × Nat} (hp : p ∈ groupLevelsB count s) :
    p.2 = s := by
  cases count with
  | zero => simp [groupLevelsB] at hp
  | succ count =>
    simp only [groupLevelsB, List.mem_cons, List.mem_replicate] at hp
    rcases hp with rfl | ⟨_, rfl⟩ <;> rfl

theorem mkEnvLevels_banks_valid {bankC3 bankOf : Nat → List Nat} {c : JointCert}
    (hbanks : ∀ s ∈ c.blockSizes, JointBankAllFacts JB bankC3 bankOf s)
    (envs : List Nat) (Rfinal : Nat) :
    ∀ l ∈ mkEnvLevels bankC3 bankOf c.headSize c.tailGroups envs Rfinal,
      JointBankValid JB l.deg l.tau l.bank := by
  have hgo : ∀ (useC3 : Bool) (items : List (Bool × Nat)) (es : List Nat) (pref : Nat),
      (∀ p ∈ items, JointBankAllFacts JB bankC3 bankOf p.2) →
      ∀ l ∈ mkEnvLevelsGo bankC3 bankOf useC3 Rfinal items es pref,
        JointBankValid JB l.deg l.tau l.bank := by
    intro useC3 items
    induction items generalizing useC3 with
    | nil => intro _ _ _ _ hl; simp [mkEnvLevelsGo] at hl
    | cons p rest ih =>
      intro es pref hall l hl
      have hp := hall p List.mem_cons_self
      cases rest with
      | nil =>
        simp only [mkEnvLevelsGo, List.mem_singleton] at hl
        subst hl
        cases useC3
        · exact hp.valid
        · exact hp.validC3
      | cons q qs =>
        simp only [mkEnvLevelsGo, List.mem_cons] at hl
        rcases hl with rfl | hl'
        · cases useC3
          · exact hp.valid
          · exact hp.validC3
        · exact ih false (es.drop 1) (pref + 24 * p.2)
            (fun x hx => hall x (List.mem_cons_of_mem _ hx)) l hl'
  apply hgo true (groupSizes c.headSize c.tailGroups) envs 0
  intro p hp
  simp only [groupSizes, List.mem_cons, List.mem_flatMap] at hp
  rcases hp with rfl | ⟨⟨s, count⟩, hsc, hpg⟩
  · exact hbanks c.headSize (by simp [JointCert.blockSizes])
  · have hps := mem_groupLevelsB_snd hpg
    rw [hps]
    apply hbanks s
    simp only [JointCert.blockSizes, List.mem_cons, List.mem_flatMap, List.mem_replicate]
    right
    refine ⟨(s, count), hsc, ?_, rfl⟩
    cases count with
    | zero => simp [groupLevelsB] at hpg
    | succ _ => exact Nat.succ_ne_zero _

/-- The eleven bounds of the union bound: the joint bounds for the narrow windows, and three
times the one-colour bounds for the wide ones. -/
def JointCert.total (c : JointCert) : List Nat :=
  c.bounds ++ ((c.marg.bounds.drop c.split).map (3 * ·))

/-- The kernel check of the one-colour certificate for the wide windows: the pruned window
check of `PackedWindows`, without the inequality between the bounds and the mass. -/
def margCertOK (bankOf : Nat → List Nat) (c : Cert) : Bool :=
  c.shape.all (fun s => decide (1 ≤ s ∧ s ≤ maxPart)) && decide (c.bounds.length = 11) &&
    decide (c.mass < B - 1) &&
    windowsOK B c.mass (condsOf W0) (c.banks bankOf) c.steps (W0.zip c.bounds)

/-- What a passing one-colour check gives. -/
structure MargFacts (bankOf : Nat → List Nat) (c : Cert) : Prop where
  sizes : ∀ s ∈ c.shape, 1 ≤ s ∧ s ≤ maxPart
  len : c.bounds.length = 11
  prod : c.mass < B - 1
  windows : windowsOK B c.mass (condsOf W0) (c.banks bankOf) c.steps (W0.zip c.bounds) = true

theorem margCertOK_facts {bankOf : Nat → List Nat} {c : Cert} (hc : margCertOK bankOf c = true) :
    MargFacts bankOf c := by
  simp only [margCertOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

/-- The cheap checks of a hybrid certificate. -/
def jointCertOK (c : JointCert) : Bool :=
  c.shape.all (fun s => decide (1 ≤ s ∧ s ≤ 10)) && decide (c.bounds.length = c.split) &&
    decide (c.split ≤ 11) && decide (1 ≤ c.mass) && decide (11 * c.mass < JB) &&
    permCountsOK c.blockSizes c.shape &&
    decide (c.total.length = 11) && decide (c.total.sum < c.mass) &&
    decide (c.marg.shape = c.shape) && margCertOK bankOf7 c.marg

/-- What a passing hybrid certificate check gives. -/
structure JointCertFacts (c : JointCert) : Prop where
  sizes : ∀ s ∈ c.shape, 1 ≤ s ∧ s ≤ 10
  len : c.bounds.length = c.split
  le : c.split ≤ 11
  massPos : 1 ≤ c.mass
  prod : 11 * c.mass < JB
  perm : c.blockSizes.Perm c.shape
  totalLen : c.total.length = 11
  totalSum : c.total.sum < c.mass
  margShape : c.marg.shape = c.shape
  marg : margCertOK bankOf7 c.marg = true

theorem jointCertOK_facts {c : JointCert} (hc : jointCertOK c = true) : JointCertFacts c := by
  simp only [jointCertOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  exact ⟨hc.1.1.1.1.1.1.1.1.1, hc.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.2,
    hc.1.1.1.1.1.2, perm_of_permCountsOK hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

/-- One narrow window `r < c.split` verified by an adjoint envelope chain and `bnbOK`. -/
def WinChecked (bankC3 bankOf : Nat → List Nat) (Rs : List Nat) (c : JointCert) (r : Nat) : Prop :=
  ∃ R0 envs,
    let lvls := mkEnvLevels bankC3 bankOf c.headSize c.tailGroups envs (Rs.getD r 0)
    envChainOK jointW 528 (Rs.getD r 0) lvls R0 0 c.mass = true ∧
    bnbOK jointW (c.bounds.getD r 0) lvls R0 0 0 1 = true

/-- **Everything the kernel checks for one hybrid certificate.** -/
structure JointCertChecked (bankC3 bankOf : Nat → List Nat) (Rs : List Nat) (c : JointCert) : Prop where
  cert : jointCertOK c = true
  kernels : ∀ r < c.split, Rs.getD r 0 = RstarOf JB (winW r)
  wins : ∀ r < c.split, WinChecked bankC3 bankOf Rs c r

theorem flatGroups_tail (bankOf : Nat → List Nat) :
    ∀ (groups : List (Nat × Nat)),
      flatGroups (groups.map fun (s, count) => (count, bankOf s)) =
        (groups.flatMap fun (s, count) => List.replicate count s).map bankOf
  | [] => rfl
  | (s, count) :: gs => by
    simp only [List.map_cons, List.flatMap_cons, flatGroups, List.map_append, List.map_replicate]
    congr 1
    exact flatGroups_tail bankOf gs

theorem flatGroups_groupsOf (bankC3 bankOf : Nat → List Nat) (c : JointCert) :
    flatGroups (c.groupsOf bankC3 bankOf) =
      bankC3 c.headSize :: (c.tailGroups.flatMap fun (s, count) => List.replicate count s).map bankOf := by
  simp only [JointCert.groupsOf, flatGroups, List.flatMap_cons, List.replicate_one,
    List.singleton_append]
  congr 1
  exact flatGroups_tail bankOf c.tailGroups

/-- **Joint certificate soundness with `C₃` shift symmetry:** for any profile `n` of shape `c.shape`,
any balanced block histograms `m`, and any centre histograms `h`, there exists a cyclic shift `δ`
such that the shifted joint distribution has total mass `c.mass` and satisfies every narrow-window
bound `r < c.split`. -/
theorem jointCert_sound_c3 {bankC3 bankOf : Nat → List Nat} {Rs : List Nat} {c : JointCert}
    (hc : JointCertChecked bankC3 bankOf Rs c)
    (hbanks : ∀ s ∈ c.shape, JointBankAllFacts JB bankC3 bankOf s)
    (hbank0 : bankOf 0 = [1]) (n : Fin 9 → Nat)
    (hshape : shapeOf n = c.shape) (m h : Fin 9 → ColorCounts)
    (hm : ∀ t, m t ∈ balancedOf (n t)) (hh : ∀ t, h t ∈ simplex (n t))
    (hN : sum9 n = 22) :
    ∃ δ : Digit,
      (convNest ((List.finRange 9).map fun t => distJ (m t) (shiftCounts δ (h t)))).sum = c.mass ∧
      ∀ r, r < c.split →
        badL (8 - (r + 4)) (7 + (r + 4))
          (convNest ((List.finRange 9).map fun t => distJ (m t) (shiftCounts δ (h t)))) ≤
          c.bounds.getD r 0 := by
  have hf := jointCertOK_facts hc.cert
  have hord : c.shape = (typeOrder n).map n := by rw [← hshape, shapeOf]
  have hperm1 : (typeOrder n).Perm ((List.finRange 9).filter fun t => n t != 0) :=
    typeOrder_perm n
  have hne : ∀ t ∈ typeOrder n, n t ≠ 0 := by
    intro t ht
    simpa using hperm1.mem_iff.mp ht
  -- Find a nonempty block `t₀ ∈ typeOrder n` of size `c.headSize`
  have hhead_mem_shape : c.headSize ∈ c.shape :=
    hf.perm.subset (by simp [JointCert.blockSizes])
  have hhead_mem_map : c.headSize ∈ (typeOrder n).map n := hord ▸ hhead_mem_shape
  obtain ⟨t₀, ht₀, hnt₀⟩ := List.mem_map.mp hhead_mem_map
  -- Choose `δ` so block `t₀` lands in `bankC3 c.headSize`
  have hbc3 := (hbanks c.headSize hhead_mem_shape).c3 (m t₀) (hnt₀ ▸ hm t₀) (h t₀) (hnt₀ ▸ hh t₀)
  obtain ⟨δ, hδ⟩ := hbc3
  refine ⟨δ, ?_⟩
  let h' : Fin 9 → ColorCounts := fun t => shiftCounts δ (h t)
  have hh' : ∀ t, h' t ∈ simplex (n t) := fun t => mem_simplex_shiftCounts δ (hh t)
  let f : Fin 9 → List Nat := fun t => distJ (m t) (h' t)
  have hpart : ∀ t, n t ≠ 0 → n t ∈ c.shape := by
    intro t ht
    rw [hord]
    exact List.mem_map.mpr ⟨t, hperm1.mem_iff.mpr (by simpa using ht), rfl⟩
  have hz : ∀ t, n t = 0 → f t = [1] := by
    intro t ht
    have hmt := hm t
    have hht := hh' t
    rw [ht, balancedOf_zero, List.mem_singleton] at hmt
    rcases hhx : h' t with ⟨a, b, d⟩
    rw [hhx, ht, mem_simplex] at hht
    simp only [f, hhx, hmt, show a = 0 by omega, show b = 0 by omega, show d = 0 by omega]
    decide
  have hmass_t : ∀ t, n t ≠ 0 → (f t).sum = tauOf (n t) := by
    intro t ht
    simp only [f, distJ_sum]
    have hht : (h' t).1 + (h' t).2.1 + (h' t).2.2 = n t := (mem_simplex _ _ _ _).mp (hh' t)
    rw [hht]
    have hsz := hf.sizes (n t) (hpart t ht)
    exact (bankFacts_all (n t) hsz.1 (by unfold maxPart; omega)).mass (m t) (hm t)
  let zs := (List.finRange 9).filter fun t => !(n t != 0)
  have hzs : ∀ D ∈ zs.map f, D = [1] := by
    intro D hD
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hD
    exact hz t (by simpa [zs] using ht)
  have hpermF : ((List.finRange 9).map f).Perm ((typeOrder n).map f ++ zs.map f) := by
    rw [← List.map_append]
    apply List.Perm.map
    exact ((hperm1.append_right zs).trans (List.filter_append_perm _ _)).symm
  have hsum_ord : (convNest ((typeOrder n).map f)).sum = c.mass := by
    rw [sum_convNest, JointCert.mass, hord, List.map_map, List.map_map]
    congr 1
    exact map_congr_mem fun t ht => hmass_t t (hne t ht)
  have hmassTotal : (convNest ((List.finRange 9).map f)).sum = c.mass := by
    have htail : tail 0 (convNest ((List.finRange 9).map f)) =
        tail 0 (convNest ((typeOrder n).map f)) := by
      rw [tail_convNest_perm hpermF, convNest_append_ones _ _ hzs]
    rw [← tail_zero, htail, tail_zero, hsum_ord]
  -- Now show `enc JB (convNest ((List.finRange 9).map f)) ∈ prodsByGroups (c.groupsOf bankC3 bankOf)`
  let restTypes := (typeOrder n).erase t₀
  have hperm_t₀ : (typeOrder n).Perm (t₀ :: restTypes) := List.perm_cons_erase ht₀
  have hperm_rest_n : (restTypes.map n).Perm
      (c.tailGroups.flatMap fun (s, count) => List.replicate count s) := by
    have h1 : (c.headSize :: restTypes.map n).Perm c.shape := by
      rw [hord, ← hnt₀, ← List.map_cons]
      exact hperm_t₀.symm.map n
    have h2 : (c.headSize :: restTypes.map n).Perm
        (c.headSize :: (c.tailGroups.flatMap fun (s, count) => List.replicate count s)) :=
      h1.trans hf.perm.symm
    exact h2.cons_inv
  let bankAt : Fin 9 → List Nat := fun t => if t = t₀ then bankC3 c.headSize else bankOf (n t)
  have hbank_t₀ : enc JB (f t₀) ∈ bankC3 c.headSize := by
    simp only [f, ← jointP_eq]
    exact hδ
  have hbank_all : ∀ t, enc JB (f t) ∈ bankAt t := by
    intro t
    by_cases ht : t = t₀
    · subst ht; simp only [bankAt, ite_true]; exact hbank_t₀
    · simp only [bankAt, ht, ite_false]
      by_cases hnt : n t = 0
      · rw [hz t hnt, hnt, hbank0]; exact List.mem_singleton.mpr rfl
      · simp only [f, ← jointP_eq]
        exact (hbanks (n t) (hpart t hnt)).mem (m t) (hm t) (h' t) (hh' t)
  have hmemAll : Forall2 (fun D b => enc JB D ∈ b) ((List.finRange 9).map f)
      ((List.finRange 9).map bankAt) :=
    forall2_map (List.finRange 9) fun t _ => hbank_all t
  have hbperm1 : ((List.finRange 9).map bankAt).Perm
      ((typeOrder n).map bankAt ++ zs.map bankAt) := by
    rw [← List.map_append]
    apply List.Perm.map
    exact ((hperm1.append_right zs).trans (List.filter_append_perm _ _)).symm
  have hq0 := mem_prods_perm hbperm1 (enc_mem_prods hmemAll)
  have ht₀_ne : n t₀ ≠ 0 := hne t₀ ht₀
  have hq1 : enc JB (convNest ((List.finRange 9).map f)) ∈ prods ((typeOrder n).map bankAt) :=
    mem_prods_append_ones hq0 (fun b hb => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      have hnt : n t = 0 := by simpa [zs] using ht
      have hne0 : t ≠ t₀ := fun e => ht₀_ne (e ▸ hnt)
      simp only [bankAt, hne0, ite_false, hnt, hbank0])
  have hnodup_ord : (typeOrder n).Nodup := hperm1.nodup_iff.mpr (List.Pairwise.filter _ nodup_finRange9)
  have ht₀_not_rest : t₀ ∉ restTypes := by
    have hnd := hperm_t₀.nodup_iff.mp hnodup_ord
    exact (List.nodup_cons.mp hnd).1
  have hrest_map : restTypes.map bankAt = restTypes.map (fun t => bankOf (n t)) := by
    apply List.map_congr_left
    intro t ht
    have hne0 : t ≠ t₀ := fun e => ht₀_not_rest (e ▸ ht)
    simp [bankAt, hne0]
  have hbperm2 : ((typeOrder n).map bankAt).Perm (flatGroups (c.groupsOf bankC3 bankOf)) := by
    rw [flatGroups_groupsOf]
    have h1 : ((typeOrder n).map bankAt).Perm
        (bankC3 c.headSize :: restTypes.map (fun t => bankOf (n t))) := by
      have hp := hperm_t₀.map bankAt
      simpa only [List.map_cons, bankAt, ite_true, hrest_map] using hp
    have h2 : (bankC3 c.headSize :: restTypes.map (fun t => bankOf (n t))).Perm
        (bankC3 c.headSize ::
          (c.tailGroups.flatMap fun (s, count) => List.replicate count s).map bankOf) := by
      apply List.Perm.cons
      have hm : restTypes.map (fun t => bankOf (n t)) = (restTypes.map n).map bankOf := by
        rw [List.map_map]; rfl
      rw [hm]
      exact hperm_rest_n.map bankOf
    exact h1.trans h2
  have hq : enc JB (convNest ((List.finRange 9).map f)) ∈
      prodsByGroups (c.groupsOf bankC3 bankOf) :=
    mem_prodsByGroups_of_flat (mem_prods_perm hbperm2 hq1)
  obtain ⟨as, hAs, hasProd⟩ := mem_prods hq
  obtain ⟨xs, hsel, hxsProd⟩ := sel_levelsOf (c.groupsOf bankC3 bankOf) as hAs
  have hprod_eq : enc JB (convNest ((List.finRange 9).map f)) = xs.prod := by
    rw [hxsProd, hasProd]
  -- Digits and length of `Dreal := convNest ((List.finRange 9).map f)`
  let Dreal := convNest ((List.finRange 9).map f)
  have hDnil : ∀ D ∈ (List.finRange 9).map f, D ≠ [] := by
    intro D hD
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hD
    simp [f, distJ]
  have hDlen : Dreal.length = 529 := by
    rw [convNest_length _ hDnil]
    simp only [List.map_map, Function.comp_def, f, distJ_length, Nat.add_sub_cancel]
    have he : (List.finRange 9).map (fun t => 24 * ((h' t).1 + (h' t).2.1 + (h' t).2.2)) =
        (List.finRange 9).map (fun t => 24 * n t) :=
      map_congr_mem fun t _ => congrArg (24 * ·) ((mem_simplex _ _ _ _).mp (hh' t))
    rw [he, sum9_eq_map]
    simp only [sum9] at hN ⊢
    omega
  have hDdig : ∀ d ∈ Dreal, d < JB := by
    intro d hd
    have hle := le_sum_of_mem hd
    have hm1 : Dreal.sum = c.mass := hmassTotal
    have hp1 := hf.prod
    omega
  refine ⟨hmassTotal, fun r hr => ?_⟩
  obtain ⟨R0, envs, hchain, hbnb⟩ := hc.wins r hr
  have hker := hc.kernels r hr
  rw [hker] at hchain
  have hsel' : Sel ((mkEnvLevels bankC3 bankOf c.headSize c.tailGroups envs
      (RstarOf JB (winW r))).map EnvLevel.toLevel) 0 xs := by
    rw [mkEnvLevels_toLevel]
    exact hsel
  have hbanks_blk : ∀ s ∈ c.blockSizes, JointBankAllFacts JB bankC3 bankOf s :=
    fun s hs => hbanks s (hf.perm.subset hs)
  have hWlt : ∀ x ∈ winW r, x < JB := by
    intro x hx
    have hi := List.idxOf_lt_length_of_mem hx
    have hget : (winW r).getD ((winW r).idxOf x) 0 = x := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
    have hle := winW_le r ((winW r).idxOf x)
    rw [hget] at hle
    exact Nat.lt_of_le_of_lt hle JB_gt
  have hip := bnbOK_sound (w := jointW) (L := 528) (bound := c.bounds.getD r 0) (M0 := c.mass)
    (W := winW r) jointW_pos (winW_length r) hWlt
    (mkEnvLevels bankC3 bankOf c.headSize c.tailGroups envs (RstarOf JB (winW r))) R0
    hchain (mkEnvLevels_banks_valid hbanks_blk envs _) hf.massPos
    (by have := hf.prod; unfold JB at this; omega)
    (by rw [← hker]; exact hbnb) hDdig hsel' hprod_eq
  -- Identify `ip 529 Dreal (winW r)` with `badL (8 - (r + 4)) (7 + (r + 4)) Dreal`
  have hbad_eq : ip 529 Dreal (winW r) = badL (8 - (r + 4)) (7 + (r + 4)) Dreal := by
    rw [ip, badL_eq_sumTo, hDlen]
    apply HammingCover.sumTo_congr
    intro code hcode
    rw [getD_winW, ite_eq_left hcode]
  rwa [hbad_eq] at hip

theorem sum9_swap (f : Fin 9 → Fin 9 → Nat) :
    sum9 (fun a => sum9 (fun b => f a b)) = sum9 (fun b => sum9 (fun a => f a b)) := by
  simp only [sum9]
  omega

theorem jointCols_sum (m : Fin 9 → ColorCounts) (cs : List (Fin 9 × Digit)) :
    (jointCols m cs).sum = (distCols m cs).sum := by
  unfold jointCols distCols
  rw [sum_convNest, sum_convNest, List.map_map, List.map_map]
  congr 1
  apply map_congr_mem
  intro t _
  simp only [Function.comp_apply]
  rw [distJ_sum, distL_sum]

/-- **The window bounds of the one-colour certificate**, for nine block distributions `f t` of a
profile `n` of the certificate's shape. -/
theorem marg_windows {bankOf : Nat → List Nat} {c : Cert} (hc : MargFacts bankOf c)
    (hbanks : ∀ s, 1 ≤ s → s ≤ maxPart → BankFacts bankOf s) (n : Fin 9 → Nat)
    (hshape : shapeOf n = c.shape) (f : Fin 9 → List Nat)
    (hzero : ∀ t, n t = 0 → f t = [1])
    (hbank : ∀ t, n t ≠ 0 → enc B (f t) ∈ bankOf (n t))
    (hmass : ∀ t, n t ≠ 0 → (f t).sum = tauOf (n t)) :
    (convNest ((List.finRange 9).map f)).sum = c.mass ∧
      ∀ r, r < 11 → winVal (7 + 1 - (r + 4)) (7 + (r + 4) + 1)
        (convNest ((List.finRange 9).map f)) ≤ c.bounds.getD r 0 := by
  obtain ⟨hsizes, hlen, hprod, hok⟩ := hc
  have hfacts : ∀ s ∈ c.order, BankFacts bankOf s := fun s hs =>
    hbanks s (hsizes s (mem_order hs)).1 (hsizes s (mem_order hs)).2
  let ord := if c.desc then (typeOrder n).reverse else typeOrder n
  have hord : c.order = ord.map n := by
    simp only [Cert.order, ord, ← hshape, shapeOf]
    split <;> simp [List.map_reverse]
  have hperm1 : ord.Perm ((List.finRange 9).filter fun t => n t != 0) := by
    have : ord.Perm (typeOrder n) := by
      simp only [ord]
      split
      · exact List.reverse_perm _
      · exact List.Perm.refl _
    exact this.trans (typeOrder_perm n)
  have hne : ∀ t ∈ ord, n t ≠ 0 := by
    intro t ht
    simpa using hperm1.mem_iff.mp ht
  let zs := (List.finRange 9).filter fun t => !(n t != 0)
  have hzs : ∀ D ∈ zs.map f, D = [1] := by
    intro D hD
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hD
    exact hzero t (by simpa [zs] using ht)
  have hperm : ((List.finRange 9).map f).Perm (ord.map f ++ zs.map f) := by
    rw [← List.map_append]
    apply List.Perm.map
    exact ((hperm1.append_right zs).trans (List.filter_append_perm _ _)).symm
  have htail : ∀ x, tail x (convNest ((List.finRange 9).map f)) = tail x (convNest (ord.map f)) := by
    intro x
    rw [tail_convNest_perm hperm, convNest_append_ones _ _ hzs]
  have hv : Forall2 (fun sb τ => ∀ q ∈ sb.2, ValidLen B τ (sb.1 + 1) q) (c.banks bankOf)
      (c.order.map tauOf) :=
    forall2_map (f := fun s => (s, bankOf s)) (g := tauOf) c.order fun s hs =>
      (hfacts s hs).valid
  have hpos : ∀ τ ∈ c.order.map tauOf, 1 ≤ τ := by
    intro τ hτ
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hτ
    exact (hfacts s hs).pos
  have hDs : Forall2 (fun D b => enc B D ∈ b) (ord.map f) ((c.banks bankOf).map Prod.snd) := by
    have e : (c.banks bankOf).map Prod.snd = ord.map fun t => bankOf (n t) := by
      simp only [Cert.banks, List.map_map, hord]
      rfl
    rw [e]
    exact forall2_map ord fun t ht => hbank t (hne t ht)
  have hsum : (convNest (ord.map f)).sum = (c.order.map tauOf).prod := by
    rw [sum_convNest, hord, List.map_map, List.map_map]
    congr 1
    exact map_congr_mem fun t ht => hmass t (hne t ht)
  have hwin := winVal_le_of_windowsOK (τs := c.order.map tauOf) (by decide) (closed_condsOf W0)
    hv hpos hprod hok hDs hsum
  refine ⟨?_, fun r hr => ?_⟩
  · rw [← tail_zero, htail 0, tail_zero, hsum]
    rfl
  · have hr1 : r < (W0.zip c.bounds).length := by simp [W0_length, hlen, hr]
    have hw := hwin _ (List.getElem_mem hr1)
    rw [List.getElem_zip, W0_getElem r (by rw [W0_length]; exact hr)] at hw
    rw [winVal_congr htail]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show r < c.bounds.length by omega)]
      using hw

/-- **The one-colour window bounds of the product set over merged blocks.** -/
theorem marg_sound_dist {bankC3 bankOf : Nat → List Nat} {Rs : List Nat} {c : JointCert}
    (hc : JointCertChecked bankC3 bankOf Rs c)
    (hbanks : ∀ s, 1 ≤ s → s ≤ maxPart → BankFacts bankOf7 s)
    (n : Fin 9 → Nat) (hshape : shapeOf n = c.shape) (m h : Fin 9 → ColorCounts)
    (hm : ∀ t, m t ∈ balancedOf (n t)) (hh : ∀ t, h t ∈ simplex (n t)) (r : Nat) (hr : r < 11) :
    winVal (7 + 1 - (r + 4)) (7 + (r + 4) + 1)
        (convNest ((List.finRange 9).map fun t => distL (m t) (h t))) ≤
      c.marg.bounds.getD r 0 := by
  have hf := jointCertOK_facts hc.cert
  have hm' := margCertOK_facts hf.marg
  have hsh : shapeOf n = c.marg.shape := hshape.trans hf.margShape.symm
  have hpart : ∀ t, n t ≠ 0 → BankFacts bankOf7 (n t) := by
    intro t ht
    have hmem : n t ∈ c.marg.shape := by
      rw [← hsh, shapeOf]
      refine List.mem_map.mpr ⟨t, (typeOrder_perm n).mem_iff.mpr (by simpa using ht), rfl⟩
    exact hbanks (n t) (hm'.sizes (n t) hmem).1 (hm'.sizes (n t) hmem).2
  refine (marg_windows hm' hbanks n hsh (fun t => distL (m t) (h t)) ?_ ?_ ?_).2 r hr
  · intro t ht
    have hmt := hm t
    have hht := hh t
    rw [ht, balancedOf_zero, List.mem_singleton] at hmt
    rcases hh' : h t with ⟨a, b, d⟩
    rw [hh', ht, mem_simplex] at hht
    rw [hmt, show a = 0 by omega, show b = 0 by omega, show d = 0 by omega]
    decide
  · intro t ht
    rw [← distP_eq]
    exact (hpart t ht).mem (m t) (hm t) (h t) (hh t)
  · intro t ht
    have hht := (mem_simplex _ _ _ _).mp (hh t)
    rw [distL_sum, hht]
    exact (hpart t ht).mass (m t) (hm t)

/-- The three colour predicates of a centre and window: a word fails the band in colour `d`. -/
def colourPreds (k i : Nat) (e : Word) : List (Word → Bool) :=
  [Digit.a, Digit.b, Digit.c].map fun d => fun w => !goodColor k i (agreeW (shiftWord d e) w)

/-- Counting is monotone along implication on the members. -/
theorem count_mono_of_imp {α : Type} {p q : α → Bool} : ∀ xs : List α,
    (∀ x ∈ xs, p x = true → q x = true) → count p xs ≤ count q xs
  | [], _ => Nat.le_refl _
  | x :: xs, h => by
    have h1 := h x List.mem_cons_self
    have h2 := count_mono_of_imp xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    show bit (p x) + count p xs ≤ bit (q x) + count q xs
    by_cases hp : p x = true
    · have hq : q x = true := h1 hp
      rw [hp, hq]
      exact Nat.add_le_add_left h2 _
    · have hpf : p x = false := by
        cases hx : p x with
        | true => exact absurd hx hp
        | false => rfl
      rw [hpf]
      show (0 + count p xs ≤ bit (q x) + count q xs)
      have hb : 0 ≤ bit (q x) := Nat.zero_le _
      omega

/-- **A word bad for a centre is bad in at least one colour.** -/
theorem count_badWord_le (P : Word → Bool) (k i : Nat) (e : Word)
    (he : e.length = 3 * k + 1) :
    count (fun w => P w && badWord k i e w) (words (3 * k + 1)) ≤
      ((colourPreds k i e).map (fun f => count (fun w => P w && f w) (words (3 * k + 1)))).sum := by
  refine Nat.le_trans (count_mono_of_imp _ ?_) (count_and_over_le (words (3 * k + 1)) P _)
  intro w hw hP
  have hPw : P w = true := ((Bool.and_eq_true _ _).mp hP).1
  have hbad : badWord k i e w = true := ((Bool.and_eq_true _ _).mp hP).2
  have hwl : w.length = 3 * k + 1 := (mem_words_iff_length w _).mp hw
  have hc : ∀ d : Digit, goodColor k i (agreeW (shiftWord d e) w) =
      goodColor k i (tally d (differenceWord e w)) := fun d =>
    by rw [tally_differenceWord d e w (by rw [he, hwl])]
  simp only [over, colourPreds, List.map_cons, List.map_nil, List.any_cons, List.any_nil]
  unfold badWord at hbad
  unfold good wordCounts at hbad
  simp only [Bool.not_eq_true'] at hbad
  simp only [hc, hPw]
  cases h0 : goodColor k i (tally .a (differenceWord e w)) with
  | false => simp
  | true =>
    cases h1 : goodColor k i (tally .b (differenceWord e w)) with
    | false => simp
    | true =>
      cases h2 : goodColor k i (tally .c (differenceWord e w)) with
      | false => simp
      | true => rw [h0, h1, h2] at hbad; exact absurd hbad (by simp)

theorem three_mul (g : Nat) : g + (g + (g + 0)) = 3 * g := by omega

theorem colourPreds_map_sum {P : Word → Bool} {k i : Nat} {e : Word} {xs : List Word} :
    ((colourPreds k i e).map (fun f => count (fun w => P w && f w) xs)).sum =
      (count (fun w => P w && !goodColor k i (agreeW (shiftWord Digit.a e) w)) xs +
        (count (fun w => P w && !goodColor k i (agreeW (shiftWord Digit.b e) w)) xs +
          (count (fun w => P w && !goodColor k i (agreeW (shiftWord Digit.c e) w)) xs + 0))) := by
  simp only [colourPreds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

theorem getD_map_of {α : Type} (f : α → Nat) (d : α) : ∀ (l : List α) (i : Nat),
    (l.map f).getD i (f d) = f (l.getD i d)
  | [], _ => by simp
  | x :: l, 0 => by simp
  | x :: l, i + 1 => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map_of f d l i

theorem getD_drop_add {α : Type} (d : α) : ∀ (n i : Nat) (l : List α),
    (l.drop n).getD i d = l.getD (n + i) d
  | 0, i, l => by simp
  | n + 1, i, [] => by simp
  | n + 1, i, x :: l => by
    simp only [List.drop_succ_cons]
    rw [getD_drop_add d n i l, show n + 1 + i = (n + i) + 1 by omega, List.getD_cons_succ]

theorem total_getD_of_lt {c : JointCert} {r : Nat} (hlen : c.bounds.length = c.split)
    (hlt : r < c.split) : c.total.getD r 0 = c.bounds.getD r 0 := by
  rw [JointCert.total, PackedCoeff.getD_append, hlen]
  simp only [hlt, ite_true]

theorem total_getD_of_le {c : JointCert} {r : Nat} (hlen : c.bounds.length = c.split)
    (hle : c.split ≤ r) : c.total.getD r 0 = 3 * c.marg.bounds.getD r 0 := by
  rw [JointCert.total, PackedCoeff.getD_append, hlen]
  simp only [Nat.not_lt.2 hle, ite_false, getD_map_of _ 0, getD_drop_add 0]
  congr 2
  omega

/-- **Tokushige's statement from one hybrid joint certificate and a coalescing.** -/
theorem statement7_of_joint_cert {bankC3 bankOf : Nat → List Nat} {Rs : List Nat} {c : JointCert}
    (hc : JointCertChecked bankC3 bankOf Rs c)
    (hbanks : ∀ s ∈ c.shape, JointBankAllFacts JB bankC3 bankOf s)
    (hbanks1 : ∀ s, 1 ≤ s → s ≤ maxPart → BankFacts bankOf7 s)
    (hbank0 : bankOf 0 = [1])
    (u : Fin 22 → Word) (hu : ∀ j, (u j).length = 22) (β : Fin 9 → Fin 9) (φ : Fin 9 → Nat)
    (hshape : shapeOf (blockSize (profile (u 0) (u 1) (u 2)) β) = c.shape)
    (hband : FirstBands 7 (profile (u 0) (u 1) (u 2)) β
      (fun b => balVec (blockSize (profile (u 0) (u 1) (u 2)) β b) (φ b))) :
    ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1) := by
  have hf := jointCertOK_facts hc.cert
  have hl : ∀ j, (ctrOf u (u 0) j).length = 3 * 7 + 1 := ctrOf_length u (u 0) hu (hu 0)
  have hv : ∀ j, (vOf (ctrOf u (u 0)) j).length = 22 := fun j => by
    rw [vOf, differences_length _ _ (by rw [hl, hl])]
    exact hl 0
  let v2 := vOf (ctrOf u (u 0)) 1
  let v3 := vOf (ctrOf u (u 0)) 2
  have h1 : v2.length = v3.length := by rw [hv, hv]
  have hn : profile (u 0) (u 1) (u 2) = fun t => (typesOf v2 v3).count t := rfl
  let m : Fin 9 → ColorCounts := fun b =>
    balVec (blockSize (profile (u 0) (u 1) (u 2)) β b) (φ b)
  have hm : ∀ b, m b ∈ balancedOf (blockSize (profile (u 0) (u 1) (u 2)) β b) := fun b =>
    balVec_mem _ _
  rw [hn] at hm hshape
  have hraw : sum9 (fun t => (typesOf v2 v3).count t) = 22 := by
    rw [← sum9_eq_map, ← total_eq_map, total_count, typesOf_length v2 v3 h1, hv]
  have hN : sum9 (blockSize (fun t => (typesOf v2 v3).count t) β) = 22 := by
    unfold blockSize
    rw [sum9_swap, sum9_congr (fun t => sum9_single (β t) (fun _ => (typesOf v2 v3).count t))]
    exact hraw
  have hlenb : 2 * 7 ≤ c.total.length + 3 := by rw [hf.totalLen]; omega
  -- The one-colour bounds, for every centre and colour
  have hcol : ∀ (e : Word), e.length = 22 → ∀ (d : Digit) (r : Nat), r < 11 →
      count (fun w => inS ((typesOf v2 v3).map β) m w &&
          !goodColor 7 (r + 4) (agreeW (shiftWord d e) w)) (words 22) ≤
        c.marg.bounds.getD r 0 := by
    intro e he d r hr
    have he' : (shiftWord d e).length = 22 := by rw [shiftWord_length, he]
    have h := count_bad_cols 7 (r + 4) (blockCols β (cols v2 v3 (shiftWord d e))) m
    have hlen : (blockCols β (cols v2 v3 (shiftWord d e))).length = 22 := by
      rw [blockCols_length β v2 v3 _ h1 (by rw [hv, he'])]
      exact hv 1
    rw [hlen] at h
    rw [blockCols_fst β _ _ _ h1 (by rw [hv, he']), blockCols_snd β _ _ _ h1 (by rw [hv, he'])] at h
    rw [h]
    refine marg_sound_dist hc hbanks1 _ hshape m _ hm ?_ r hr
    intro t
    exact wordCounts_esub_blocks_mem β v2 v3 (shiftWord d e) h1 (by rw [hv, he']) t
  have hbad : ∀ r, r < c.total.length →
      count (fun w => inS ((typesOf v2 v3).map β) m w &&
        badWord 7 (r + 4) (vOf (ctrOf u (u 0)) (r + 3)) w) (words (3 * 7 + 1)) ≤
          c.total.getD r 0 := by
    intro r hr
    let e := vOf (ctrOf u (u 0)) (r + 3)
    have he : v2.length = e.length := by rw [hv, hv]
    by_cases hrs : r < c.split
    · obtain ⟨δ, _, hbound_r⟩ := jointCert_sound_c3 hc hbanks hbank0 _ hshape m _ hm
        (wordCounts_esub_blocks_mem β v2 v3 e h1 he) hN
      have hshift_eq : count (fun w => inS ((typesOf v2 v3).map β) m w &&
            badWord 7 (r + 4) e w) (words 22) =
          count (fun w => inS ((typesOf v2 v3).map β) m w &&
            badWord 7 (r + 4) (shiftWord δ e) w) (words 22) :=
        count_congr_mem fun w _ => by rw [badWord_shiftWord]
      have he' : v2.length = (shiftWord δ e).length := by rw [shiftWord_length]; exact he
      have h := count_total_bad_cols 7 (r + 4)
        (blockCols β (cols v2 v3 (shiftWord δ e))) m
        ((blockCols_length β v2 v3 _ h1 he').trans (hv 1))
      rw [blockCols_fst β _ _ _ h1 he', blockCols_snd β _ _ _ h1 he'] at h
      have hjc : jointCols m (blockCols β (cols v2 v3 (shiftWord δ e))) =
          convNest ((List.finRange 9).map fun t =>
            distJ (m t) (shiftCounts δ (wordCounts (esub t (blockCols β (cols v2 v3 e)))))) := by
        unfold jointCols
        exact congrArg convNest (List.map_congr_left fun t _ => by
          rw [wordCounts_esub_blocks_shift])
      rw [show (3 * 7 + 1 : Nat) = 22 from rfl, hshift_eq, h, hjc, total_getD_of_lt hf.len hrs]
      exact hbound_r r hrs
    · have hle : c.split ≤ r := Nat.le_of_not_lt hrs
      have hr11 : r < 11 := by
        have := hf.totalLen
        omega
      have hc1 := count_badWord_le (fun w => inS ((typesOf v2 v3).map β) m w) 7 (r + 4)
        e (by rw [hv])
      have hsum : ((colourPreds 7 (r + 4) e).map (fun f =>
          count (fun w => inS ((typesOf v2 v3).map β) m w && f w) (words (3 * 7 + 1)))).sum ≤
          3 * c.marg.bounds.getD r 0 := by
        have e3 : e.length = 22 := by rw [hv]
        have ha := hcol e e3 Digit.a r hr11
        have hb := hcol e e3 Digit.b r hr11
        have hcc := hcol e e3 Digit.c r hr11
        have h3 : 3 * c.marg.bounds.getD r 0 =
            c.marg.bounds.getD r 0 + (c.marg.bounds.getD r 0 + (c.marg.bounds.getD r 0 + 0)) :=
          (three_mul _).symm
        rw [colourPreds_map_sum, h3]
        exact Nat.add_le_add ha (Nat.add_le_add hb (Nat.add_le_add hcc (Nat.le_refl _)))
      refine Nat.le_trans hc1 (Nat.le_trans hsum ?_)
      rw [total_getD_of_le hf.len hle]
      exact Nat.le_refl _
  have hsum : c.total.sum < count (inS ((typesOf v2 v3).map β) m) (words (3 * 7 + 1)) := by
    have h := count_inS_cols (blockCols β (cols v2 v3 v2)) m
    rw [blockCols_fst β _ _ _ h1 rfl, blockCols_length β _ _ _ h1 rfl, hv] at h
    obtain ⟨δ, hmass_eq, _⟩ := jointCert_sound_c3 hc hbanks hbank0 _ hshape m _ hm
      (wordCounts_esub_blocks_mem β v2 v3 v2 h1 rfl) hN
    have hsame_sum : (distCols m (blockCols β (cols v2 v3 v2))).sum =
        (convNest ((List.finRange 9).map fun t =>
          distJ (m t) (shiftCounts δ (wordCounts (esub t (blockCols β (cols v2 v3 v2))))))).sum := by
      unfold distCols
      rw [sum_convNest, sum_convNest, List.map_map, List.map_map]
      exact congrArg List.prod (map_congr_mem fun t _ => by
        simp only [Function.comp_apply, distJ_sum, distL_sum]
        rcases wordCounts (esub t (blockCols β (cols v2 v3 v2))) with ⟨a, b, d⟩
        cases δ
        · rfl
        · simp only [shiftCounts]; rw [show a + b + d = d + a + b by omega]
        · simp only [shiftCounts]; rw [show a + b + d = b + d + a by omega])
    rw [h, hsame_sum, hmass_eq]
    exact hf.totalSum
  obtain ⟨w, hw, hg⟩ := exists_good_word_total_of 7 (ctrOf u (u 0)) hl
    (inS ((typesOf v2 v3).map β) m) (first_three_blocks 7 (ctrOf u (u 0)) hl β m hband)
    c.total hlenb hbad hsum
  exact ⟨w, hw, statement_witness 7 u hu w hw hg⟩

end TokushigeJointCheck

#print axioms TokushigeJointCheck.exists_good_word_total_of
#print axioms TokushigeJointCheck.jointBankFor_of_checks
#print axioms TokushigeJointCheck.jointBankC3For_of_checks
#print axioms TokushigeJointCheck.marg_windows
#print axioms TokushigeJointCheck.jointCert_sound_c3
#print axioms TokushigeJointCheck.marg_sound_dist
#print axioms TokushigeJointCheck.count_badWord_le
#print axioms TokushigeJointCheck.statement7_of_joint_cert

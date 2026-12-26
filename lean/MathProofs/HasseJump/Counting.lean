import MathProofs.HasseJump.Covers

/-!
# Minimum-jump extensions and the parsimonious lift

The *minimum-jump extensions* of a finite relation `R` are its linear extensions with the most
bumps (`minJumpExts`); a bump is a consecutive comparable pair, so among extensions of a fixed
set the most bumps are the fewest jumps (`mem_minJumpExts_iff_jumps`). `minJumpCount` counts
them.

Extensions with exactly `k` bumps are in bijection with the dense position maps with `k` bumps
(`bumpPosEquiv`). With `orderEquiv` of `PairLift.lean` this gives the **parsimonious lift**:
for a strict order `lt`, the minimum-jump extensions of the lift of its cover relation are as
many as the linear extensions of `lt` (`minJumpCount_lift`). The lift has a known optimum, one
jump less than its number of vertices (`jumps_minJumpExts_lift`), and every minimum-jump
extension of it bumps exactly the private pairs (`nextOf_minJumpExts_lift`).
-/

namespace HasseJump

open Finset
open HasseTreedepth

section Counting

variable {X : Type*} [DecidableEq X] [Fintype X] {R : X → X → Prop} [DecidableRel R]

/-- The greatest number of bumps of a linear extension of `S`; zero when `S` has no
extension. -/
noncomputable def maxBumps (S : Finset X) : ℕ := (exts R S).sup (bumps R)

omit [Fintype X] in
theorem bumps_le_maxBumps {S : Finset X} {w : List X} (h : w ∈ exts R S) :
    bumps R w ≤ maxBumps (R := R) S := Finset.le_sup h

omit [Fintype X] in
theorem maxBumps_le {S : Finset X} {k : ℕ} (h : ∀ w ∈ exts R S, bumps R w ≤ k) :
    maxBumps (R := R) S ≤ k := Finset.sup_le h

omit [Fintype X] in
theorem maxBumps_mem {S : Finset X} (h : (exts R S).Nonempty) :
    ∃ w ∈ exts R S, bumps R w = maxBumps (R := R) S := by
  obtain ⟨w₀, hw₀⟩ := h
  have hs : (exts R S).Nonempty := ⟨w₀, hw₀⟩
  obtain ⟨w, hw, hle⟩ :=
    (Finset.le_sup'_iff hs (f := bumps R) (a := (exts R S).sup' hs (bumps R))).1 le_rfl
  rw [Finset.sup'_eq_sup hs] at hle
  refine ⟨w, hw, le_antisymm ?_ hle⟩
  show bumps R w ≤ (exts R S).sup (bumps R)
  rw [← Finset.sup'_eq_sup hs]
  exact Finset.le_sup' (f := bumps R) hw

omit [DecidableEq X] [Fintype X] in
/-- A list with fewer than two elements has no bumps. -/
theorem bumps_lt_two (w : List X) (h : w.length < 2) : bumps R w = 0 := by
  cases w with
  | nil => exact bumps_nil
  | cons a l =>
    cases l with
    | nil => exact bumps_singleton a
    | cons b l => exact absurd h (by simp)

omit [DecidableEq X] [Fintype X] in
/-- A list of `m` elements has at most `m - 1` bumps. -/
theorem bumps_le_length_sub (w : List X) : bumps R w ≤ w.length - 1 := by
  cases w with
  | nil => rw [bumps_nil]; exact le_rfl
  | cons a l =>
    cases l with
    | nil => rw [bumps_singleton]; exact le_rfl
    | cons b l =>
      have h2 := bumps_lt_length_of_two (lt := R) a b l
      rw [List.length_cons, List.length_cons] at h2 ⊢
      omega

omit [Fintype X] [DecidableRel R] in
/-- An extension of `S` has the elements of `S`. -/
theorem length_isExt' {S : Finset X} {w : List X} (h : IsExt R S w) : w.length = S.card := by
  obtain ⟨hnd, hmem, _⟩ := h
  have hs : w.toFinset = S := by
    ext x
    simpa using hmem x
  rw [← List.toFinset_card_of_nodup hnd, hs]

omit [Fintype X] in
/-- The greatest number of bumps is below the number of elements. -/
theorem maxBumps_le_card_sub (S : Finset X) : maxBumps (R := R) S ≤ S.card - 1 := by
  refine maxBumps_le fun w hw => ?_
  calc bumps R w ≤ w.length - 1 := bumps_le_length_sub w
    _ = S.card - 1 := by rw [length_isExt' (mem_exts.1 hw)]

/-- The minimum-jump extensions of `S`: its extensions with the most bumps. -/
noncomputable def minJumpExts (S : Finset X) : Finset (List X) :=
  (exts R S).filter fun w => bumps R w = maxBumps (R := R) S

/-- The number of minimum-jump extensions of `S`. -/
noncomputable def minJumpCount (S : Finset X) : ℕ := (minJumpExts (R := R) S).card

omit [Fintype X] in
theorem mem_minJumpExts {S : Finset X} {w : List X} :
    w ∈ minJumpExts (R := R) S ↔ w ∈ exts R S ∧ bumps R w = maxBumps (R := R) S := by
  simp [minJumpExts]

/-- The jumps of a list: its consecutive pairs that are not bumps. -/
def jumps (w : List X) : ℕ := w.length - 1 - bumps R w

omit [Fintype X] in
/-- **The most bumps are the fewest jumps.** -/
theorem mem_minJumpExts_iff_jumps {S : Finset X} {w : List X} (h : w ∈ exts R S) :
    w ∈ minJumpExts (R := R) S ↔ jumps (R := R) w = S.card - 1 - maxBumps (R := R) S := by
  rw [mem_minJumpExts, jumps, length_isExt' (mem_exts.1 h)]
  constructor
  · rintro ⟨_, he⟩
    rw [he]
  · intro he
    refine ⟨h, ?_⟩
    have hb := bumps_le_maxBumps (R := R) h
    have hm := maxBumps_le_card_sub (R := R) S
    omega

/-! ### Extensions with `k` bumps as position maps -/

section Pos

variable (R)

open Classical in
/-- **Extensions of the whole type with exactly `k` bumps**, as lists and as position maps. -/
noncomputable def bumpPosEquiv [Std.Irrefl R] (n : ℕ) (hn : n = Fintype.card X) (k : ℕ) :
    ↥((exts R univ).filter fun w => bumps R w = k) ≃
    {pos : X → ℕ // Dense n pos ∧ (∀ a b, R a b → pos a < pos b) ∧ (bumpSet R pos).card = k}
  where
  toFun w := by
    have hw := mem_exts.1 (mem_filter.mp w.2).1
    have hp := pos_of_mem_exts (mem_filter.mp w.2).1
    have hmem : ∀ x, x ∈ w.1 := fun x => (hw.2.1 x).2 (mem_univ x)
    refine ⟨posUnder w.1, ?_, hp.2, ?_⟩
    · rw [hn]
      exact hp.1
    · rw [← bumps_eq_card hw.1 hmem]
      exact (mem_filter.mp w.2).2
  invFun pos := by
    have hsurj : ∀ k < Fintype.card X, ∃ a, pos.1 a = k := fun k hk => pos.2.1.2.1 k (by
      rw [hn]
      exact hk)
    have hbnd : ∀ a, pos.1 a < Fintype.card X := fun a => hn ▸ pos.2.1.2.2 a
    have he : IsExt R univ (listUnder pos.1 (Fintype.card X) hsurj) :=
      isExt_listUnder pos.1 _ pos.2.1.1 hsurj hbnd pos.2.2.1
    have hmem : ∀ x, x ∈ listUnder pos.1 (Fintype.card X) hsurj := fun x => (he.2.1 x).2 (mem_univ x)
    refine ⟨listUnder pos.1 (Fintype.card X) hsurj, mem_filter.2 ⟨mem_exts.2 he, ?_⟩⟩
    rw [bumps_eq_card he.1 hmem, posUnder_listUnder pos.2.1.1 hsurj hbnd]
    exact pos.2.2.2
  left_inv w := by
    have hw := mem_exts.1 (mem_filter.mp w.2).1
    have hp := pos_of_mem_exts (mem_filter.mp w.2).1
    exact Subtype.ext (listUnder_posUnder' w.1 hw.1 (length_isExt hw) hp.1.2.1)
  right_inv pos :=
    Subtype.ext (posUnder_listUnder pos.2.1.1 (fun k hk => pos.2.1.2.1 k (hn ▸ hk))
      (fun a => hn ▸ pos.2.1.2.2 a))

open Classical in
/-- The position maps with `k` bumps form a finite type, along the equivalence with the
extensions that have `k` bumps. -/
@[instance_reducible] noncomputable def bumpPosFintype [Std.Irrefl R]
    (n : ℕ) (hn : n = Fintype.card X) (k : ℕ) :
    Fintype {pos : X → ℕ // Dense n pos ∧ (∀ a b, R a b → pos a < pos b) ∧
      (bumpSet R pos).card = k} :=
  Fintype.ofEquiv _ (bumpPosEquiv R n hn k)

theorem card_exts_bumps [Std.Irrefl R] {n : ℕ} (hn : n = Fintype.card X) (k : ℕ) :
    ((exts R univ).filter fun w => bumps R w = k).card =
      @Fintype.card {pos : X → ℕ // Dense n pos ∧ (∀ a b, R a b → pos a < pos b) ∧
        (bumpSet R pos).card = k} (bumpPosFintype R n hn k) := by
  classical
  have hcard :=
    @Fintype.card_congr _ _ _ (bumpPosFintype R n hn k) (bumpPosEquiv R n hn k)
  symm
  rw [← hcard, Fintype.card_coe]

end Pos

end Counting

section Parsimony

variable {V : Type*} [DecidableEq V] [Fintype V] {lt : V → V → Prop} [DecidableRel lt]
  [Std.Irrefl lt] [IsTrans V lt]

omit [DecidableRel lt] [Std.Irrefl lt] [IsTrans V lt] in
theorem exts_nonempty [IsStrictOrder V lt] : (exts lt univ).Nonempty := by
  have h := extCount_pos (lt := lt) univ
  exact Finset.card_pos.mp h

omit [DecidableEq V] [DecidableRel lt] in
theorem predRank_covers {a b : V} (h : Covers lt a b) : predRank lt a < predRank lt b :=
  predRank_strict (covers_lt h)

/-- **The lift has at most `|V|` bumps, and some extension attains them.** -/
theorem maxBumps_lift : maxBumps (R := LiftRel (Covers lt)) univ = Fintype.card V := by
  have order : IsStrictOrder V lt := by
    exact { irrefl := fun a h => irrefl_of lt a h, trans := fun a b c h₁ h₂ => trans_of lt h₁ h₂ }
  refine le_antisymm (maxBumps_le fun w hw => ?_) ?_
  · rw [bumps_eq_card (mem_exts.1 hw).1 fun x => ((mem_exts.1 hw).2.1 x).2 (mem_univ x)]
    exact bumpBound _ _
  · obtain ⟨w₀, hw₀⟩ := exts_nonempty (lt := lt)
    have hw₀' : w₀ ∈ exts (Covers lt) univ := by
      rw [exts_covers]
      exact hw₀
    have hpos := pos_of_mem_exts hw₀'
    have h := orderEquiv (Covers lt) (fun x h => irrefl_of lt x h.1) (predRank lt) predRank_covers
      (Fintype.card V)
    have hb := (h.toFun ⟨posUnder w₀, hpos⟩).2.2.2
    have hd := (h.toFun ⟨posUnder w₀, hpos⟩).2.1
    have hr := (h.toFun ⟨posUnder w₀, hpos⟩).2.2.1
    have he : IsExt (LiftRel (Covers lt)) univ
        (listUnder (h.toFun ⟨posUnder w₀, hpos⟩).1 (2 * Fintype.card V) hd.2.1) :=
      isExt_listUnder _ _ hd.1 hd.2.1 hd.2.2 hr
    have hmem : ∀ x, x ∈ listUnder (h.toFun ⟨posUnder w₀, hpos⟩).1 (2 * Fintype.card V) hd.2.1 :=
      fun x => (he.2.1 x).2 (mem_univ x)
    have hcard : bumps (LiftRel (Covers lt))
        (listUnder (h.toFun ⟨posUnder w₀, hpos⟩).1 (2 * Fintype.card V) hd.2.1) = Fintype.card V := by
      rw [bumps_eq_card he.1 hmem, posUnder_listUnder hd.1 hd.2.1 hd.2.2]
      exact hb
    calc Fintype.card V = bumps (LiftRel (Covers lt))
          (listUnder (h.toFun ⟨posUnder w₀, hpos⟩).1 (2 * Fintype.card V) hd.2.1) := hcard.symm
      _ ≤ _ := bumps_le_maxBumps (mem_exts.2 he)

/-- **Parsimonious lift.** The minimum-jump extensions of the lift of the cover relation of a
strict order are as many as the linear extensions of the order. -/
theorem minJumpCount_lift :
    minJumpCount (R := LiftRel (Covers lt)) univ = extCount lt univ := by
  have hn : 2 * Fintype.card V = Fintype.card (Node V) := by
    show 2 * Fintype.card V = Fintype.card (V × Bool)
    rw [Fintype.card_prod, Fintype.card_bool]
    ring
  have e := orderEquiv (Covers lt) (fun x h => irrefl_of lt x h.1) (predRank lt) predRank_covers
    (Fintype.card V)
  have hcard := @Fintype.card_congr _ _ _ (bumpPosFintype (LiftRel (Covers lt)) _ hn
    (Fintype.card V)) e
  rw [minJumpCount, minJumpExts, maxBumps_lift,
    card_exts_bumps (LiftRel (Covers lt)) hn (Fintype.card V), ← hcard, card_extPos, extCount_covers]

/-- **Known optimum.** Every minimum-jump extension of the lift has one jump fewer than the
order has elements. -/
theorem jumps_minJumpExts_lift {w : List (Node V)}
    (h : w ∈ minJumpExts (R := LiftRel (Covers lt)) univ) :
    jumps (R := LiftRel (Covers lt)) w = Fintype.card V - 1 := by
  rw [jumps, length_isExt' (mem_exts.1 (mem_minJumpExts.1 h).1), card_univ,
    Fintype.card_prod, Fintype.card_bool, (mem_minJumpExts.1 h).2, maxBumps_lift]
  omega

/-- **Unique optimal bump set.** In every minimum-jump extension of the lift, each lower copy
is followed by its own upper copy: its bumps are exactly the private pairs. -/
theorem nextOf_minJumpExts_lift {w : List (Node V)}
    (h : w ∈ minJumpExts (R := LiftRel (Covers lt)) univ) (v : V) :
    nextOf w (v, false) = some (v, true) := by
  have he := mem_exts.1 (mem_minJumpExts.1 h).1
  have hmem : ∀ x : Node V, x ∈ w := fun x => (he.2.1 x).2 (mem_univ x)
  have hb : (bumpSet (LiftRel (Covers lt)) (posUnder w)).card = Fintype.card V := by
    rw [← bumps_eq_card he.1 hmem, (mem_minJumpExts.1 h).2, maxBumps_lift]
  have hpack := packedOfMax (Covers lt) (posUnder w) (posUnder_injective_of_mem hmem) (predRank lt)
    predRank_covers hb
  exact (nextOf_eq_some_iff he.1).2 ⟨hmem _, hmem _, hpack v⟩

end Parsimony

end HasseJump

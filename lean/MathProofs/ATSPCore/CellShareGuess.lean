import MathProofs.ATSPCore.CellShareSearch
import MathProofs.ATSPCore.TypedGuessSearch

/-! The guess search with one shared engine. The guess search of
`TypedGuessSearch` runs, inside one enumeration level per component of the
guess, the deletion search for the guess, whose code holds the guess engine
once per depth. Here that search is the shared search of `CellShareSearch` on
the search cells, and its body the shared engine on the same cells. Inlined,
the shared guess search is exactly `guessSearchCmd` (`share_guess`), so
`cell_guessSearch` applies unchanged. Stored, its main command has at most
`shareCode n d + 2 + a(12(n²+1)+23) + 24n + 46` nodes, with no engine gate, and
its body the engine once; both are laid out (`sLaidOut_guess`) and so assembled
within the sixth power of their dimensions, and the written images determine
the guess search. -/
noncomputable section
namespace ATSPCore.Cells
open Finset Circuit Emit
open scoped Classical

section Program
variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
  (b a : ℕ)

/-- The guess engine as a body on the cells of the guess search. -/
def guessBody (o : Emit.Order V) : Cmd ((V ⊕ V) ⊕ GCell V I b a) :=
  (searchBody o (guessNet V I b a)).rename (Sum.map id Sum.inl)

/-- The shared deletion search for the guess; a found core raises the hit cell. -/
def guessSearchAtS (o : Emit.Order V) (m : ℕ) : SCmd (GCell V I b a) Unit (V ⊕ V) :=
  .seq ((shareSearch (X := Address V I b ⊕ GuessSlot V a) o (min m (Fintype.card V))).rename Sum.inl)
    (.gate (· || ·) (hitCell V I b a) (.inl .found) (hitCell V I b a))

/-- The levels of the types around the shared search. -/
def typeLevelsS (o : Emit.Order V) (m : ℕ) : (k : ℕ) → k ≤ a → SCmd (GCell V I b a) Unit (V ⊕ V)
  | 0, _ => guessSearchAtS V I b a o m
  | k+1, hk => SCmd.levelRun (repsLevel V I b a ⟨k, hk⟩) (Fintype.card (Option (V × V)))
      (Enum.items (Option (V × V))) (hitCell V I b a) (typeLevelsS o m k (Nat.le_of_succ_le hk))

/-- The shared guess search: the anchor level, the second-label level, the
levels of the types and the shared search. -/
def shareGuess (o : Emit.Order V) (m : ℕ) : SCmd (GCell V I b a) Unit (V ⊕ V) :=
  SCmd.levelRun (anchorLevel V I b a) (Fintype.card V) (Enum.items V) (hitCell V I b a)
    (SCmd.levelRun (secondLevel V I b a) (Fintype.card V) (Enum.items V) (hitCell V I b a)
      (typeLevelsS V I b a o m a le_rfl))

theorem guessAt_share (o : Emit.Order V) (m : ℕ) :
    (guessSearchAtS V I b a o m).inline (fun _ => guessBody V I b a o) = guessSearchAt V I b a o m := by
  have e := SCmd.inline_rename (Sum.inl : Slot (Address V I b ⊕ GuessSlot V a) V → GCell V I b a)
    (fun _ => searchBody o (guessNet V I b a))
    (shareSearch (X := Address V I b ⊕ GuessSlot V a) o (min m (Fintype.card V)))
  simp only [guessSearchAtS, guessSearchAt, SCmd.inline, guessBody]
  rw [e, share_search]

theorem typeLevels_share (o : Emit.Order V) (m : ℕ) : ∀ (k : ℕ) (hk : k ≤ a),
    (typeLevelsS V I b a o m k hk).inline (fun _ => guessBody V I b a o) = typeLevels V I b a o m k hk
  | 0, _ => guessAt_share V I b a o m
  | k+1, hk => by
      simp only [typeLevelsS, typeLevels, SCmd.inline_levelRun, typeLevels_share o m k]

/-- Inlined, the shared guess search is the guess search. -/
theorem share_guess (o : Emit.Order V) (m : ℕ) :
    (shareGuess V I b a o m).inline (fun _ => guessBody V I b a o) = guessSearchCmd V I b a o m := by
  simp only [shareGuess, guessSearchCmd, secondRun, SCmd.inline_levelRun, typeLevels_share]

end Program

/-- The node bound of the stored shared guess search. -/
def shareGuessCode (n d a : ℕ) : ℕ := shareCode n d + 2 + a * (12 * (n * n + 1) + 23) + 24 * n + 46

section Size
variable {V I : Type} [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
  {b a : ℕ}

omit [Fintype I] [Enum I] [DecidableEq V] [DecidableEq I] in
lemma typeLevelsS_size (o : Emit.Order V) (m : ℕ) : ∀ (k : ℕ) (hk : k ≤ a),
    ((typeLevelsS V I b a o m k hk).enc (Emit.Order.sum o o).items).size =
      ((shareSearch (X := Address V I b ⊕ GuessSlot V a) o (min m (Fintype.card V))).enc
        (Emit.Order.sum o o).items).size + 2 + k * (12 * (Fintype.card V * Fintype.card V + 1) + 23)
  | 0, _ => by
      simp only [typeLevelsS, guessSearchAtS, SCmd.enc, SCmd.enc_rename, Cmd.size, size_rename]
      omega
  | k+1, hk => by
      simp only [typeLevelsS]
      rw [SCmd.size_enc_levelRun, typeLevelsS_size o m k, reps_count]
      ring

omit [DecidableEq I] in
/-- The stored main command of the shared guess search keeps no engine gate. -/
theorem shareGuess_size (o : Emit.Order V) (m : ℕ) :
    ((shareGuess V I b a o m).enc (Emit.Order.sum o o).items).size ≤
      shareGuessCode (Fintype.card V) (min m (Fintype.card V)) a := by
  have h := shareSearch_size (X := Address V I b ⊕ GuessSlot V a) o (guessNet V I b a)
    (min m (Fintype.card V))
  simp only [shareGuess]
  rw [SCmd.size_enc_levelRun, SCmd.size_enc_levelRun, typeLevelsS_size, Emit.Enum.count]
  unfold shareGuessCode
  omega

omit [DecidableEq I] in
lemma typeLevelsS_binds (o : Emit.Order V) (m : ℕ) {g : ℕ} (hg : (guessNet V I b a).ops.length ≤ g) :
    ∀ (k : ℕ) (hk : k ≤ a), (typeLevelsS V I b a o m k hk).Binds
      (GAllowed V I b a g (min m (Fintype.card V)))
  | 0, _ =>
      ⟨SCmd.binds_rename ((SCmd.binds_of_uses (shareSearch_uses (c := guessNet V I b a) o _)).mono
        fun _ hz => allowed_mono hz hg le_rfl), trivial⟩
  | k+1, hk => SCmd.binds_levelRun _ _ _ _ (typeLevelsS_binds o m hg k (Nat.le_of_succ_le hk))

omit [DecidableEq I] in
/-- The shared guess search binds its calls to the frames of the search. -/
lemma shareGuess_binds (o : Emit.Order V) (m : ℕ) {g : ℕ} (hg : (guessNet V I b a).ops.length ≤ g) :
    (shareGuess V I b a o m).Binds (GAllowed V I b a g (min m (Fintype.card V))) :=
  SCmd.binds_levelRun _ _ _ _ (SCmd.binds_levelRun _ _ _ _ (typeLevelsS_binds o m hg a le_rfl))

end Size
end ATSPCore.Cells

/-! ### Layout of the shared guess search -/

namespace ATSPCore.Build
open Finset Circuit ATSPCore.Cells ATSPCore.Emit
open scoped Classical

open scoped Circuit.GuessSlot

/-- The room bound of the stored main command of the shared guess search: the
room of the guess search and one flag per parameter and the call flag. -/
def shareGuessRoomBound (n i b a g d : ℕ) : ℕ :=
  inputBits n i b + (2 * n + a * (n * n + 1)) + (guessCells n g d a + (2 * n + 1))

variable {V I : Type} [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
  {b a : ℕ}

lemma shareGuess_outside (o : Emit.Order V) (m : ℕ) :
    (((shareGuess V I b a o m).enc (Emit.Order.sum o o).items).cells \
        (guessInputs V I b a).image Sum.inl).card ≤
      guessCells (Fintype.card V) (guessGates (Fintype.card V) a b) (min m (Fintype.card V)) a +
        (2 * Fintype.card V + 1) := by
  have hg := guess_size (V := V) (I := I) b a
  have u0 : (shareGuess V I b a o m).Uses
      (GAllowed V I b a (guessGates (Fintype.card V) a b) (min m (Fintype.card V))) :=
    SCmd.uses_of_inline (body := fun _ => guessBody V I b a o)
      (by rw [share_guess]; exact guessSearchCmd_uses o m hg le_rfl) (shareGuess_binds o m hg)
  have u := SCmd.uses_enc (Emit.Order.sum o o).items u0
  have sub : ((shareGuess V I b a o m).enc (Emit.Order.sum o o).items).cells \
      (guessInputs V I b a).image Sum.inl ⊆
      (gRoom V I b a (guessGates (Fintype.card V) a b) (min m (Fintype.card V))).image Sum.inl ∪
        univ.image Sum.inr := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
    have q := u.cells z h1
    rcases z with x | p
    · refine mem_union_left _ (mem_image_of_mem _ (mem_gRoom q fun i e => h2 ?_))
      subst e
      exact mem_image_of_mem _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact card_image_le.trans (card_gRoom _ _)
  · refine card_image_le.trans (le_of_eq ?_)
    simp [Fintype.card_sum]
    omega

lemma guessBody_outside (o : Emit.Order V) :
    ((guessBody V I b a o).cells \
        ((searchInputs (Address V I b ⊕ GuessSlot V a) V).image Sum.inr).image (Sum.map id Sum.inl)).card ≤
      2 * Fintype.card V + (guessGates (Fintype.card V) a b + Fintype.card V + 2 +
        (5 * Fintype.card V + 4)) := by
  have h := body_outside (X := Address V I b ⊕ GuessSlot V a) o (guess_size (V := V) (I := I) b a)
  calc _ ≤ (((searchBody o (guessNet V I b a)).cells \
          (searchInputs (Address V I b ⊕ GuessSlot V a) V).image Sum.inr).image
            (Sum.map id Sum.inl : (V ⊕ V) ⊕ Slot (Address V I b ⊕ GuessSlot V a) V →
              (V ⊕ V) ⊕ GCell V I b a)).card := by
        refine card_le_card fun z hz => ?_
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
        rw [guessBody, cells_rename] at h1
        obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
        exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hw, fun hw' => h2 (mem_image_of_mem _ hw')⟩)
    _ ≤ _ := card_image_le.trans h

/-- The shared guess search is laid out: its main command, with one call per
depth of the search and no engine gate, within `shareGuessRoomBound`,
`shareGuessCode` and the width of the guess search; its body, the guess engine
once, within `bodyRoomBound`, `2g+2n+3` and the same width. -/
theorem sLaidOut_guess (o : Emit.Order V) (m : ℕ) :
    SLaidOut (Emit.Order.sum o o).items (shareGuess V I b a o m) (fun _ => guessBody V I b a o)
      (shareGuessRoomBound (Fintype.card V) (Fintype.card I) b a (guessGates (Fintype.card V) a b)
        (min m (Fintype.card V)))
      (shareGuessCode (Fintype.card V) (min m (Fintype.card V)) a)
      (Fintype.card V * Fintype.card V + 1)
      (bodyRoomBound (Fintype.card (Address V I b ⊕ GuessSlot V a)) (Fintype.card V)
        (guessGates (Fintype.card V) a b))
      (2 * guessGates (Fintype.card V) a b + 2 * Fintype.card V + 3)
      (Fintype.card V * Fintype.card V + 1) := by
  have h2 := top_le_pow (Fintype.card V * Fintype.card V + 1)
  refine ⟨laidOut_room _ _ _ _ _ _ (card_image_le.trans (card_guessInputs V I b a))
      (shareGuess_outside o m) (shareGuess_size o m) ?_,
    fun _ => laidOut_room _ _ _ _ _ _ (card_image_le.trans (card_image_le.trans
      (card_searchInputs (Address V I b ⊕ GuessSlot V a) V)))
      (guessBody_outside o) ?_ ?_⟩
  · have t := SCmd.top_enc (Emit.Order.sum o o).items (fun _ => guessBody V I b a o) (shareGuess V I b a o m)
    rw [share_guess] at t
    have t2 := guessSearchCmd_top V I b a o m
    omega
  · rw [guessBody, size_rename, searchBody_size]
    have := guess_size (V := V) (I := I) b a
    unfold guessGates
    omega
  · have t : (guessBody V I b a o).top = 0 := by
      rw [guessBody, Cmd.top_rename]
      exact Cmd.top_net _ _ _ _ _ _ _ _
    rw [t]
    exact Nat.zero_le _

/-- The written images of the stored main command and of the body determine the
guess search among the shared commands and bodies within the same bounds. -/
theorem share_guess_unique (o : Emit.Order V) (m : ℕ) :
    ∃ S : Finset (GCell V I b a ⊕ (Unit ⊕ (V ⊕ V))),
      S.card ≤ shareGuessRoomBound (Fintype.card V) (Fintype.card I) b a (guessGates (Fintype.card V) a b)
        (min m (Fintype.card V)) ∧
    ∃ Sb : Unit → Finset ((V ⊕ V) ⊕ GCell V I b a),
      (∀ i, (Sb i).card ≤ bodyRoomBound (Fintype.card (Address V I b ⊕ GuessSlot V a)) (Fintype.card V)
        (guessGates (Fintype.card V) a b)) ∧
      ∀ s : Store (TRoom (shareGuessCode (Fintype.card V) (min m (Fintype.card V)) a)
          (Nat.clog 2 (S.card + 1)) (Fintype.card V * Fintype.card V + 1) S.card),
        (∀ x, s (.inl x) = treeBlueprint _ _ _ (cellIndex S)
          ((shareGuess V I b a o m).enc (Emit.Order.sum o o).items) x) →
      ∀ sb : (i : Unit) → Store (TRoom (2 * guessGates (Fintype.card V) a b + 2 * Fintype.card V + 3)
          (Nat.clog 2 ((Sb i).card + 1)) (Fintype.card V * Fintype.card V + 1) (Sb i).card),
        (∀ i x, sb i (.inl x) = treeBlueprint _ _ _ (cellIndex (Sb i)) (guessBody V I b a o) x) →
        ∃ (s' : Store (TRoom (shareGuessCode (Fintype.card V) (min m (Fintype.card V)) a)
            (Nat.clog 2 (S.card + 1)) (Fintype.card V * Fintype.card V + 1) S.card))
          (sb' : (i : Unit) → Store (TRoom (2 * guessGates (Fintype.card V) a b + 2 * Fintype.card V + 3)
            (Nat.clog 2 ((Sb i).card + 1)) (Fintype.card V * Fintype.card V + 1) (Sb i).card)),
          (∀ y, s' (.inr y) = treeImage _ _ (lineCell S)
            ((shareGuess V I b a o m).enc (Emit.Order.sum o o).items) y) ∧
          (∀ i y, sb' i (.inr y) = treeImage _ _ (lineCell (Sb i)) (guessBody V I b a o) y) ∧
          ∀ (m'' : SCmd (GCell V I b a) Unit (V ⊕ V)) (b'' : Unit → Cmd ((V ⊕ V) ⊕ GCell V I b a)),
            (m''.enc (Emit.Order.sum o o).items).cells ⊆ S →
            (m''.enc (Emit.Order.sum o o).items).size ≤
              shareGuessCode (Fintype.card V) (min m (Fintype.card V)) a →
            (m''.enc (Emit.Order.sum o o).items).top ≤ 2 ^ (Fintype.card V * Fintype.card V + 1) →
            (∀ i, (b'' i).cells ⊆ Sb i) →
            (∀ i, (b'' i).size ≤ 2 * guessGates (Fintype.card V) a b + 2 * Fintype.card V + 3) →
            (∀ i, (b'' i).top ≤ 2 ^ (Fintype.card V * Fintype.card V + 1)) →
            treeImage _ _ (lineCell S) (m''.enc (Emit.Order.sum o o).items) = (fun y => s' (.inr y)) →
            (∀ i, treeImage _ _ (lineCell (Sb i)) (b'' i) = (fun y => sb' i (.inr y))) →
            m''.inline b'' = guessSearchCmd V I b a o m := by
  rw [← share_guess V I b a o m]
  exact (sLaidOut_guess o m).unique (Emit.Order.sum o o).full

end ATSPCore.Build

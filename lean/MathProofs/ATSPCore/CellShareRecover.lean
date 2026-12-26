import MathProofs.ATSPCore.CellShareFront

/-! The recovery with shared engines. The recovery of `CellDispatch` runs the
front end and then, after a found core, the continuation. Here the front end is
the shared front end of `CellShareFront` on the cells of the recovery, so its
engines are stored once each, one per capped depth. Inlined, the shared
recovery is exactly `recoverCmd` (`share_recover`), so `cell_recover` applies
unchanged; it still assumes the optimization kits through `Optimizes`, as
`recoverCmd` does. Stored, its main command has at most `shareRecoverCode`
nodes; both it and its bodies are laid out (`sLaidOut_recover`) under the
hypotheses of `laidOut_recover` on the kits. -/
noncomputable section
namespace ATSPCore.Cells
open Finset Circuit
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {b e : ℕ}

local notation "n₀" => Fintype.card V

set_option synthInstance.maxSize 256

section Program
variable [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

variable (V I b e) in
/-- The engine of capped depth `t` as a body on the cells of the recovery. -/
def recoverBody (o : Emit.Order V) (t : Fin (n₀ + 1)) : Cmd ((V ⊕ V) ⊕ RunCell V I b e) :=
  (frontBody V I b o t).rename (Sum.map id Sum.inl)

/-- The shared recovery: the shared front end, then the continuation. -/
def shareRecover (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    (opt : ℕ → Cmd (RunCell V I b e)) : SCmd (RunCell V I b e) (Fin (n₀ + 1)) (V ⊕ V) :=
  .seq ((shareFront V I b o J K).rename Sum.inl)
    (.ofCmd (.test foundAt (continueCmd o c j opt) (clearScalar answerAt)))

/-- Inlined, the shared recovery is the recovery. -/
theorem share_recover (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    (opt : ℕ → Cmd (RunCell V I b e)) :
    (shareRecover o J K c j opt).inline (recoverBody V I b e o) = recoverCmd o J K c j opt := by
  have h := SCmd.inline_rename (Sum.inl : Cell V I b → RunCell V I b e) (frontBody V I b o)
    (shareFront V I b o J K)
  have hb : recoverBody V I b e o = fun i => (frontBody V I b o i).rename (Sum.map id Sum.inl) := rfl
  simp only [shareRecover, recoverCmd, SCmd.inline, SCmd.inline_ofCmd]
  rw [hb, h, share_front]

end Program

/-- The node bound of the stored shared recovery. -/
def shareRecoverCode (n a b J K e j C : ℕ) :=
  shareFrontCode n a b J K + contCode n e j C + 2*(e+2) + 3

section Resources
variable [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

/-- The stored main command of the shared recovery keeps no engine gate of the
search. -/
theorem shareRecover_size (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    {opt : ℕ → Cmd (RunCell V I b e)} {C : ℕ} (hC : ∀ t, (opt t).size ≤ C) :
    ((shareRecover o J K c j opt).enc (Emit.Order.sum o o).items).size ≤
      shareRecoverCode n₀ (Fintype.card I) b J K e j C := by
  have f := shareFront_size (I := I) (b := b) o J K
  have k := continue_code (I := I) o c j hC
  simp only [shareRecover, SCmd.enc, SCmd.enc_rename, SCmd.enc_ofCmd, Cmd.size, size_rename,
    Cmd.rename, size_clearScalar]
  unfold shareRecoverCode
  omega

end Resources
end ATSPCore.Cells

/-! ### Layout of the shared recovery -/

namespace ATSPCore.Build
open Finset Circuit ATSPCore.Cells
open scoped Classical

set_option synthInstance.maxSize 256

/-- The room bound of the stored main command of the shared recovery: the room
of the recovery and that of the stored shared front end. -/
def shareRecoverRoomBound (n a b J K e j W : ℕ) : ℕ :=
  (inputBits n a b + J + K) +
    ((frontCells n a b + fallCells n e n j + selCells n e + n * W) + (frontCells n a b + (3 * n + 1)))

variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]
  (b e : ℕ)

lemma shareRecover_outside (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    (opt : ℕ → Cmd (RunCell V I b e)) {Ω : Finset (RunCell V I b e)} {W : ℕ}
    (hΩ : ∀ t, (opt t).cells ⊆ Ω) (hW : Ω.card ≤ W) :
    (((shareRecover o J K c j opt).enc (Emit.Order.sum o o).items).cells \
        (recoverInputs V I b e J K).image Sum.inl).card ≤
      (frontCells (Fintype.card V) (Fintype.card I) b + fallCells (Fintype.card V) e (Fintype.card V) j +
        selCells (Fintype.card V) e + Fintype.card V * W) +
      (frontCells (Fintype.card V) (Fintype.card I) b + (3 * Fintype.card V + 1)) := by
  have hF := shareFront_outside V I b o J K
  have hR := recover_outside V I b e o J K c j opt hΩ hW
  have sub : ((shareRecover o J K c j opt).enc (Emit.Order.sum o o).items).cells \
      (recoverInputs V I b e J K).image Sum.inl ⊆
      ((recoverCmd o J K c j opt).cells \ recoverInputs V I b e J K).image Sum.inl ∪
      ((((shareFront V I b o J K).enc (Emit.Order.sum o o).items).cells \
        (frontInputs V I b J K).image Sum.inl).image
          (Sum.map Sum.inl id : Cell V I b ⊕ (Fin (Fintype.card V + 1) ⊕ (V ⊕ V)) →
            RunCell V I b e ⊕ (Fin (Fintype.card V + 1) ⊕ (V ⊕ V)))) := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
    simp only [shareRecover, SCmd.enc, SCmd.enc_rename, SCmd.enc_ofCmd, Cmd.cells, cells_rename,
      mem_union] at h1
    rcases h1 with h1 | h1
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
      refine mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hw, fun hw' => h2 ?_⟩))
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hw'
      exact mem_image_of_mem _ (mem_image_of_mem _ hx)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
      refine mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨?_, fun hy' => h2 (mem_image_of_mem _ hy')⟩))
      simp only [recoverCmd, Cmd.cells, mem_union]
      exact Or.inr hy
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · exact card_image_le.trans hR
  · exact card_image_le.trans hF

lemma recoverBody_outside (o : Emit.Order V) (t : Fin (Fintype.card V + 1)) :
    ((recoverBody V I b e o t).cells \
        (((searchInputs (Address V I b) V).image Sum.inr).image (Sum.map id Sum.inl)).image
          (Sum.map id Sum.inl)).card ≤
      2 * Fintype.card V + (obstructionGates (Fintype.card V) (Fintype.card I) b (Fintype.card V) +
        Fintype.card V + 2 + (5 * Fintype.card V + 4)) := by
  refine le_trans (card_le_card (t := ((frontBody V I b o t).cells \
      ((searchInputs (Address V I b) V).image Sum.inr).image (Sum.map id Sum.inl)).image
        (Sum.map id (Sum.inl : Cell V I b → RunCell V I b e))) ?_)
    (card_image_le.trans (frontBody_outside V I b o t))
  intro z hz
  obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
  rw [recoverBody, cells_rename] at h1
  obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hw, fun hw' => h2 (mem_image_of_mem _ hw')⟩)

/-- The shared recovery is laid out under the hypotheses of `laidOut_recover`
on the kits: its main command within `shareRecoverRoomBound`,
`shareRecoverCode` and the width of the recovery; each of its bodies, the
engine of one capped depth once, within `bodyRoomBound` and `2g+2n+3`. -/
theorem sLaidOut_recover (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    (opt : ℕ → Cmd (RunCell V I b e)) {C v W : ℕ} (Ω : Finset (RunCell V I b e))
    (hC : ∀ t, (opt t).size ≤ C) (hT : ∀ t, (opt t).top ≤ 2 ^ v) (hΩ : ∀ t, (opt t).cells ⊆ Ω)
    (hW : Ω.card ≤ W) :
    SLaidOut (Emit.Order.sum o o).items (shareRecover o J K c j opt) (recoverBody V I b e o)
      (shareRecoverRoomBound (Fintype.card V) (Fintype.card I) b J K e j W)
      (shareRecoverCode (Fintype.card V) (Fintype.card I) b J K e j C)
      (recoverWidth (Fintype.card V) o.items.length v)
      (bodyRoomBound (Fintype.card (Address V I b)) (Fintype.card V)
        (obstructionGates (Fintype.card V) (Fintype.card I) b (Fintype.card V)))
      (2 * obstructionGates (Fintype.card V) (Fintype.card I) b (Fintype.card V) +
        2 * Fintype.card V + 3) (recoverWidth (Fintype.card V) o.items.length v) := by
  obtain ⟨-, -, -, hv, -⟩ := laidOut_recover V I b e o J K c j opt Ω hC hT hΩ hW
  have one : 1 ≤ 2 ^ recoverWidth (Fintype.card V) o.items.length v := Nat.one_le_two_pow
  refine ⟨?_, fun t => ?_⟩
  · refine laidOut_room ((shareRecover o J K c j opt).enc (Emit.Order.sum o o).items)
      ((recoverInputs V I b e J K).image Sum.inl) _ _ _ _
      (card_image_le.trans (card_recoverInputs V I b e J K))
      (shareRecover_outside V I b e o J K c j opt hΩ hW) (shareRecover_size o J K c j hC) ?_
    have te := SCmd.top_enc (Emit.Order.sum o o).items (recoverBody V I b e o)
        (shareRecover o J K c j opt)
    rw [share_recover] at te
    omega
  · refine laidOut_room _ _ _ _ _ _ (card_image_le.trans (card_image_le.trans (card_image_le.trans
      (card_searchInputs (Address V I b) V)))) (recoverBody_outside V I b e o t) ?_ ?_
    · have hg := (oracle_size (V := V) (I := I) b t.val).trans
        (Meter.monotone_gates (Nat.le_of_lt_succ t.isLt) _ _)
      rw [recoverBody, frontBody, size_rename, size_rename, searchBody_size]
      omega
    · have z : (recoverBody V I b e o t).top = 0 := by
        rw [recoverBody, frontBody, Cmd.top_rename, Cmd.top_rename]
        exact Cmd.top_net _ _ _ _ _ _ _ _
      rw [z]
      exact Nat.zero_le _

end ATSPCore.Build

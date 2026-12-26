import MathProofs.ATSPCore.CellShareFallbackKit

/-! One stored fallback for the entire recovery. The extra body has no
formal inputs, so its calls bind all unused parameters to the found bit. -/
noncomputable section
namespace ATSPCore.Cells
open Circuit
open scoped Classical
set_option synthInstance.maxSize 256

lemma Cmd.rename_self {A : Type} (p : Cmd A) : p.rename id = p := by
  induction p <;> simp_all [Cmd.rename]

variable {V I : Type} [Fintype V] [Fintype I] {b e : ℕ}
local notation "n₀" => Fintype.card V

abbrev Compact (V I : Type) [Fintype V] [Fintype I] (b e : ℕ) :=
  SCmd (RunCell V I b e) (Option (Fin (Fintype.card V + 1))) (V ⊕ V)

def fallCall : Compact V I b e := .call none (fun _ => foundAt)

variable [DecidableEq V]

def compactCont (o : Emit.Order V) : Compact V I b e :=
  if 1 < n₀ then
    .seq (.ofCmd (tallyCmd I b e o)) (.seq (.ofCmd (flagCmd V I b e))
      (.test bigAt (.pick depthAt (fun _ => fallCall) 0 (n₀-1)) fallCall))
  else .ofCmd (each (lanes e) fun l => put l.isNone (answerAt l))

variable [Emit.Enum V] [Emit.Enum I] [DecidableEq I]

variable (I b) in
def compactBody (o : Emit.Order V) (c : Arithmetic e) (j : ℕ) :
    Option (Fin (n₀ + 1)) → Cmd ((V ⊕ V) ⊕ RunCell V I b e)
  | none => (fallFirst I o c j).rename Sum.inr
  | some t => recoverBody V I b e o t

def compactRecover (o : Emit.Order V) (J K : ℕ) : Compact V I b e :=
  .seq (((shareFront V I b o J K).rename Sum.inl).reindex some)
    (.test foundAt (compactCont o) (.ofCmd (clearScalar answerAt)))

theorem compact_inline (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ) :
    (compactRecover o J K).inline (compactBody I b o c j) =
      recoverCmd o J K c j (fun _ => fallFirst I o c j) := by
  have call : fallCall.inline (compactBody I b o c j) = fallFirst I o c j := by
    rw [fallCall, SCmd.inline, compactBody, Cmd.rename_rename]
    exact Cmd.rename_self _
  rw [← share_recover]
  simp only [compactRecover, shareRecover, SCmd.inline, SCmd.inline_reindex, SCmd.inline_ofCmd]
  congr 2
  unfold compactCont continueCmd
  split <;> simp only [SCmd.inline, SCmd.inline_pick, SCmd.inline_ofCmd, call]

def compactContCode (n e : ℕ) :=
  (2*n + n*(4*n+2) + 3) + n*((n+1)*2+1) + n*(2*(n+n)+2+1) + 2*(n+n)+2 + 2*(e+2)+4

omit [DecidableEq V] [Emit.Enum V] [Emit.Enum I] [DecidableEq I] in
lemma compactCont_size (o : Emit.Order V) :
    ((compactCont (I := I) (b := b) (e := e) o).enc (Emit.Order.sum o o).items).size ≤
      compactContCode n₀ e := by
  unfold compactCont compactContCode
  split
  next hn =>
    have tally := size_count (countAt (V := V) (I := I) (b := b) (e := e)) tickAt n₀ o.items
      resultAt
    rw [o.count] at tally
    have inner (t : ℕ) : (pickCmd (countAt (V := V) (I := I) (b := b) (e := e))
        (fun p => put (decide ((t+1)*(n₀-p) < p)) bigAt) 0 n₀).size ≤ (n₀+1)*2 :=
      (size_pick _ _ (B := 1) n₀ 0 fun _ _ _ => le_rfl).trans (by omega)
    have flag := size_pick (depthAt (V := V) (I := I) (b := b) (e := e))
      (fun t => pickCmd countAt (fun p => put (decide ((t+1)*(n₀-p) < p)) bigAt) 0 n₀)
      (n₀-1) 0 fun t _ _ => inner t
    have hc : ((fallCall (V := V) (I := I) (b := b) (e := e)).enc
        (Emit.Order.sum o o).items).size = 2*(n₀+n₀)+2 := by
      rw [fallCall, SCmd.enc, SCmd.size_callCode, (Emit.Order.sum o o).count, Fintype.card_sum]
    have kits := size_pick (fun i => Sum.inl (depthAt i))
      (fun _ => ((fallCall (V := V) (I := I) (b := b) (e := e)).enc
        (Emit.Order.sum o o).items)) (n₀-1) 0 fun _ _ _ => hc.le
    have eq : n₀ - 1 + 1 = n₀ := by omega
    rw [eq] at flag kits
    simp only [SCmd.enc, SCmd.enc_ofCmd, SCmd.enc_pick, Cmd.size, size_rename, tallyCmd, flagCmd]
    omega
  next =>
    simp only [SCmd.enc_ofCmd, size_rename, put, size_each_gate, lanes_length]
    omega

def compactCode (n a b J K e : ℕ) :=
  shareFrontCode n a b J K + compactContCode n e + 2*(e+2)+3

theorem compact_size (o : Emit.Order V) (J K : ℕ) :
    ((compactRecover (I := I) (b := b) (e := e) o J K).enc (Emit.Order.sum o o).items).size ≤
      compactCode n₀ (Fintype.card I) b J K e := by
  have f := shareFront_size (I := I) (b := b) o J K
  have g := compactCont_size (I := I) (b := b) (e := e) o
  simp only [compactRecover, SCmd.enc, SCmd.enc_reindex, SCmd.enc_rename, SCmd.enc_ofCmd,
    Cmd.size, size_rename, size_clearScalar, compactCode]
  omega

end ATSPCore.Cells

namespace ATSPCore.Build
open Circuit ATSPCore.Cells
open scoped Classical
set_option synthInstance.maxSize 256

lemma layout_of_nodes {A : Type} [DecidableEq A] {p : Cmd A} {k v : ℕ}
    (h : p.size ≤ k) (t : p.top ≤ 2 ^ v) : LaidOut p (3*k) k v :=
  ⟨p.cells, p.card_cells_le_size_mul.trans (Nat.mul_le_mul_left 3 h), h, t,
    tree_constructed_of_size _ _ (Finset.Subset.refl _) _ _⟩

variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b e : ℕ)
local notation "n₀" => Fintype.card V

/-- The main command and each stored body have separate rooms. Only the
extra body needs the fallback code bound. -/
theorem sLaidOut_compact (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ) :
    let M := compactCode n₀ (Fintype.card I) b J K e
    let B := max (fallCode n₀ e n₀ j + 2)
      (2 * obstructionGates n₀ (Fintype.card I) b n₀ + 2 * n₀ + 3)
    let v := recoverWidth n₀ o.items.length (evalWidth o.items.length n₀)
    SLaidOut (Emit.Order.sum o o).items (compactRecover o J K) (compactBody I b o c j)
      (3*M) M v (3*B) B v := by
  intro M B v
  let p : Cmd (RunCell V I b e) := fallFirst I o c j
  have h := fallFirst_size (b := b) (I := I) o c j
  have ht : p.top ≤ 2 ^ evalWidth o.items.length n₀ :=
    fallFirst_top V I b e o c j fun a =>
      (fall_top o c n₀ j a).trans ((eval_top o o c n₀ j).trans (eval_top_le _ _))
  refine ⟨layout_of_nodes (compact_size o J K) ?_, fun i => ?_⟩
  · obtain ⟨-, -, -, t, -⟩ := laidOut_recover V I b e o J K c j (fun _ => p) p.cells
      (fun _ => h) (fun _ => ht) (fun _ => Finset.Subset.refl _) le_rfl
    apply (SCmd.top_enc _ (compactBody I b o c j) _).trans
    rw [compact_inline]
    exact max_le Nat.one_le_two_pow t
  · cases i with
    | none =>
      rw [compactBody]
      apply layout_of_nodes
      · rw [size_rename]
        exact h.trans (le_max_left _ _)
      · rw [Cmd.top_rename]
        exact ht.trans (Nat.pow_le_pow_right (by decide)
          ((le_max_right _ _).trans (le_max_right _ _)))
    | some i =>
      obtain ⟨-, -, hs, ht', -⟩ := (sLaidOut_recover_fallback V I b e o J K c j).2 i
      exact layout_of_nodes (hs.trans (le_max_right _ _)) ht'

end ATSPCore.Build

import MathProofs.HasseJump.AnnotationCompareTime

/-! # Addresses in the two generated lists
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

variable {A I : Type} {k : ℕ} {p : Test A} {e : A → I}

def locate (p : Test A) (k : ℕ) (xs : List A) (a : A) :=
  (xs.map fun x => (p k x a).toNat).idxOf 1

theorem locate_eq [DecidableEq I] (h : Tests k p e) (xs : List A) (a : A) :
    locate p k xs a = (xs.map e).idxOf (e a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold locate at ih ⊢
    rw [List.map_cons,List.map_cons]
    by_cases t : e x = e a
    · rw [(h x a).mpr t,t,Bool.toNat_true,List.idxOf_cons_self,List.idxOf_cons_self]
    · rw [Bool.eq_false_iff.mpr (mt (h x a).mp t),Bool.toNat_false,
        List.idxOf_cons_ne _ (show (0 : ℕ) ≠ 1 by decide),List.idxOf_cons_ne _ t,ih]

theorem TestTime.locateTime [Code A] {M : CostModel} (h : TestTime M p) :
    PTS M fun z : ℕ × List A × A => locate p z.1 z.2.1 z.2.2 := by
  have bit : PTS M fun z : (ℕ × List A × A) × A => p z.1.1 z.2 z.1.2.2 :=
    h.use PTS.fst.fst' PTS.snd PTS.fst.snd'.snd'
  have num : PTS M Bool.toNat := PTS.ident.recode fun _ => rfl
  exact Certificate.pts_idx (PTS.map₂ (F := fun (z : ℕ × List A × A) x => (p z.1 x z.2.2).toNat)
    PTS.snd.fst' (bit.comp num)) (PTS.const 1)

abbrev Pool := ℕ × List (Entry ℕ) × List Mask

def pool (k : ℕ) : Pool :=
  (k,CountProgram.Distinct.keep (sameEntry k) (entries k),
    CountProgram.Distinct.keep (sameMask k) (masks k))

set_option synthInstance.maxSize 1024 in
theorem can_pool (M : CostModel) : Can M pool :=
  (can_pts PTS.ident).pair ((time_entry.keepList (can_entries M)).pair
    (time_mask.keepList (can_masks M)))

variable [NeZero k]

theorem pool_entries (k : ℕ) [NeZero k] :
    (pool k).2.1.map (entryRead (colour k)) = (reports k).unique := by
  rw [pool,CountProgram.Distinct.decode _ _ (tests_entry (k := k)),entries_eq,Domain.unique]

theorem pool_masks (k : ℕ) [NeZero k] :
    (pool k).2.2.map (maskRead k) = (matrices k).unique := by
  rw [pool,CountProgram.Distinct.decode _ _ (tests_mask (k := k)),masks_eq,Domain.unique]

def address (u : Pool) (s : Entry ℕ) := locate sameEntry u.1 u.2.1 s
def panelId (u : Pool) (p : Mask) := locate sameMask u.1 u.2.2 p

theorem address_eq (x : Entry ℕ) :
    address (pool k) x = (reports k).addr (entryRead (colour k) x) := by
  change locate sameEntry k (pool k).2.1 x = _
  rw [locate_eq (tests_entry (k := k)),pool_entries,Domain.addr]

theorem panelId_eq (p : Mask) :
    panelId (pool k) p = (matrices k).addr (maskRead k p) := by
  change locate sameMask k (pool k).2.2 p = _
  rw [locate_eq (tests_mask (k := k)),pool_masks,Domain.addr]

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire

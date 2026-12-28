import MathProofs.HasseJump.BagCertificate
import MathProofs.HasseJump.BagOutputSize

/-! # Checking both endpoints of a reported width interval

The lower endpoint comes from failed separator probes. The upper
endpoint comes from the supplied bags, which need not be the bags
produced by the separator search.
-/

namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param

/-- No monotonicity of the test, and no upper bound on t, is required. -/
theorem seek_le_success (ok : ℕ → Bool) {t : ℕ} (ht : ok t = true)
    (n i : ℕ) (lo : i ≤ t) : seek ok n i ≤ t := by
  induction n generalizing i with
  | zero => exact lo
  | succ n ih =>
    rw [seek]
    split
    · exact lo
    · rename_i h
      have ne : i ≠ t := fun e => h (e.symm ▸ ht)
      exact ih (i+1) (by omega)

variable (P : Poset)

def probeAt (t : ℕ) : Bool := Probe.test (List.range P.code.N) (coverRows P.code) t

theorem probeAt_guess : probeAt P (guess P.code) = true := by
  rw [probeAt,Probe.test_cover]
  exact (guess_spec P).2

theorem guess_le_probe {t : ℕ} (h : probeAt P t = true) : guess P.code ≤ t := by
  rw [probeAt,Probe.test_cover] at h
  exact seek_le_success _ h P.code.N 0 (Nat.zero_le _)

def firstBit (t : ℕ) : Bool :=
  probeAt P t && decide (∀ i ∈ List.range t, probeAt P i ≠ true)

theorem firstBit_iff (t : ℕ) : firstBit P t = true ↔ t = guess P.code := by
  rw [firstBit,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ok,before⟩
    refine le_antisymm (le_of_not_gt ?_) (guess_le_probe P ok)
    exact fun lt => before _ (List.mem_range.mpr lt) (probeAt_guess P)
  · rintro rfl
    exact ⟨probeAt_guess P,fun _ hi ok =>
      (not_lt_of_ge (guess_le_probe P ok)) (List.mem_range.mp hi)⟩

def bagsBit (k : ℕ) (w : BagTree.Tape) : Bool :=
  letI : DecidableRel (HasseAdj P.code.rel) := fun x y =>
    inferInstanceAs (Decidable (Covers P.code.rel x y ∨ Covers P.code.rel y x))
  BagTree.checkTape (HasseAdj P.code.rel) k w

theorem bagsBit_iff (k : ℕ) (w : BagTree.Tape) :
    bagsBit P k w = true ↔ BagTree.width w = k ∧
      ∃ T : BagTree (Fin P.code.N), w = BagTree.write Fin.val T ∧
        BagTree.Valid (HasseAdj P.code.rel) T k := by
  letI : DecidableRel (HasseAdj P.code.rel) := fun x y =>
    inferInstanceAs (Decidable (Covers P.code.rel x y ∨ Covers P.code.rel y x))
  exact BagTree.checkTape_iff (HasseAdj P.code.rel) k w

def reportBit (a : BagReport) : Bool :=
  bagsBit P a.2.1 a.2.2 &&
    (decide (a.1 ≤ a.2.1 ∧ a.2.1 ≤ 5*(a.1+1) ∧ a.2.2.length ≤ 2*P.code.N+1) &&
      firstBit P a.1)

theorem reportBit_iff (a : BagReport) :
    reportBit P a = true ↔
      (BagTree.width a.2.2 = a.2.1 ∧
        ∃ T : BagTree (Fin P.code.N), a.2.2 = BagTree.write Fin.val T ∧
          BagTree.Valid (HasseAdj P.code.rel) T a.2.1) ∧
      (a.1 ≤ a.2.1 ∧ a.2.1 ≤ 5*(a.1+1) ∧ a.2.2.length ≤ 2*P.code.N+1) ∧
      a.1 = guess P.code := by
  simp only [reportBit,Bool.and_eq_true,bagsBit_iff,decide_eq_true_eq,firstBit_iff]

theorem reportBit_bounds {a : BagReport} (h : reportBit P a = true) :
    a.1 ≤ treewidth (HasseAdj P.code.rel) ∧ treewidth (HasseAdj P.code.rel) ≤ a.2.1 := by
  obtain ⟨⟨_,T,_,valid⟩,_,eq⟩ := (reportBit_iff P a).mp h
  exact ⟨eq.le.trans (guess_spec P).1,
    Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.code.rel) t}) valid.treewidth⟩

theorem width_of_match {a : BagReport} (h : reportBit P a = true) (eq : a.1 = a.2.1) :
    treewidth (HasseAdj P.code.rel) = a.1 := by
  obtain ⟨lo,hi⟩ := reportBit_bounds P h
  exact le_antisymm (hi.trans eq.ge) lo

theorem decompose_checked : reportBit P (decompose P) = true := by
  obtain ⟨lo,hi,bd,len,T,valid,w,_⟩ := decompose_spec P
  exact (reportBit_iff P _).mpr ⟨⟨rfl,T,w,valid⟩,⟨lo.trans hi,bd,len⟩,rfl⟩

end HasseJump.Frontier.Transfer.Traversal

import MathProofs.Erdos902.PaleyRepair.Model

/-!
# The Paley tournament of order 67 has property `S_4`

Every one of the `C(67, 4) = 766480` four-element vertex sets of `P₆₇` has a common
dominator. The kernel checks this on the in-neighbourhood masks `inP` (the common dominators
of a set are the bitwise AND of its in-neighbourhood masks), and `paley_hasSchutte4` turns
the check into the `Finset` statement `HasSchutte 4 paley`.

This fact is not used in the proof of the headline. It is recorded because the
argument's description starts from it.
-/

namespace PaleyRepair

open List

/-- All 67 bits set. -/
def full67 : ℕ := 2 ^ 67 - 1

theorem inMaskP_eq : (List.range 67).map inP = inMaskP := by decide +kernel

/-- One step of the scan: AND in the next in-neighbourhood mask. -/
def andStep (acc m : ℕ) : ℕ := acc &&& m

/-- The check for the 4-sets whose smallest vertex is `i`. -/
noncomputable def quadsFrom (i : ℕ) : Bool :=
  allSubF andStep (fun acc => acc != 0) 3 (andStep full67 (inMaskP.getD i 0)) (inMaskP.drop (i + 1))

theorem quadsFrom_chunk0 : allL quadsFrom (List.range' 0 2) = true := by
  decide +kernel

theorem quadsFrom_chunk1 : allL quadsFrom (List.range' 2 2) = true := by
  decide +kernel

theorem quadsFrom_chunk2 : allL quadsFrom (List.range' 4 2) = true := by
  decide +kernel

theorem quadsFrom_chunk3 : allL quadsFrom (List.range' 6 3) = true := by
  decide +kernel

theorem quadsFrom_chunk4 : allL quadsFrom (List.range' 9 3) = true := by
  decide +kernel

theorem quadsFrom_chunk5 : allL quadsFrom (List.range' 12 4) = true := by
  decide +kernel

theorem quadsFrom_chunk6 : allL quadsFrom (List.range' 16 5) = true := by
  decide +kernel

theorem quadsFrom_chunk7 : allL quadsFrom (List.range' 21 9) = true := by
  decide +kernel

theorem quadsFrom_chunk8 : allL quadsFrom (List.range' 30 37) = true := by
  decide +kernel

theorem quadsFrom_all : ∀ i < 67, quadsFrom i = true := by
  intro i hi
  rcases (by omega : (0 ≤ i ∧ i < 2) ∨ (2 ≤ i ∧ i < 4) ∨ (4 ≤ i ∧ i < 6) ∨ (6 ≤ i ∧ i < 9) ∨ (9 ≤ i ∧ i < 12) ∨ (12 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 21) ∨ (21 ≤ i ∧ i < 30) ∨ (30 ≤ i ∧ i < 67)) with h | h | h | h | h | h | h | h | h
  · exact allL_range'_of quadsFrom_chunk0 h.1 h.2
  · exact allL_range'_of quadsFrom_chunk1 h.1 h.2
  · exact allL_range'_of quadsFrom_chunk2 h.1 h.2
  · exact allL_range'_of quadsFrom_chunk3 h.1 h.2
  · exact allL_range'_of quadsFrom_chunk4 h.1 h.2
  · exact allL_range'_of quadsFrom_chunk5 h.1 h.2
  · exact allL_range'_of quadsFrom_chunk6 h.1 h.2
  · exact allL_range'_of quadsFrom_chunk7 h.1 h.2
  · exact allL_range'_of quadsFrom_chunk8 h.1 h.2

theorem inMaskP_length : inMaskP.length = 67 := by decide +kernel

/-- Kernel check: every 4-sublist of the mask list has a nonzero AND (in nine pieces). -/
theorem paley_quads_dominated :
    allSubF andStep (fun acc => acc != 0) 4 full67 inMaskP = true :=
  (allSubF_succ_iff_getD andStep (fun acc => acc != 0) 3 full67 inMaskP 0).2
    fun i hi => quadsFrom_all i (inMaskP_length ▸ hi)

/-- **`P₆₇` has property `S_4`.** -/
theorem paley_hasSchutte4 : HasSchutte 4 paley := by
  intro s hs
  set t := (s.image ZMod.val).sort (· ≤ ·) with ht
  have hval : Function.Injective (ZMod.val : ZMod 67 → ℕ) := ZMod.val_injective 67
  have hlen : t.length = 4 := by
    rw [ht, Finset.length_sort, Finset.card_image_of_injective _ hval, hs]
  have hlt : ∀ x ∈ s.image ZMod.val, x < 67 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact ZMod.val_lt y
  have hsub : t.map inP <+ inMaskP := inMaskP_eq ▸ (sort_sublist_range hlt).map inP
  have hP := (allSubF_iff _ _ 4 full67 inMaskP).1 paley_quads_dominated (t.map inP) hsub
    (by rw [List.length_map, hlen])
  rw [bne_iff_ne, ne_eq] at hP
  obtain ⟨w, hw⟩ := exists_testBit_of_ne_zero' hP
  have hfold : ∀ (l : List ℕ) (a : ℕ), l.foldl andStep a = l.foldl (· &&& ·) a := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons m l ih => intro a; exact ih _
  rw [hfold, testBit_foldl_and, Bool.and_eq_true, List.all_eq_true] at hw
  have hw67 : w < 67 := by
    have := hw.1
    simp only [full67, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at this
    exact this
  refine ⟨(w : ZMod 67), fun x hx => ?_⟩
  rw [paley_iff_inP, ZMod.val_natCast, Nat.mod_eq_of_lt hw67]
  have hxt : x.val ∈ t := by
    rw [ht, Finset.mem_sort]
    exact Finset.mem_image_of_mem _ hx
  exact hw.2 _ (List.mem_map_of_mem hxt)

end PaleyRepair

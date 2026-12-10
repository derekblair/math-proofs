import MathProofs.Erdos902.PaleyRepair.Model

/-!
# The 330 holes of `T = P₆₇ − 66`

A *hole* of `T` is a 4-element vertex set with no common dominator in `T`. This file lists
the holes explicitly (`holeLists`) and proves, with kernel checks over the bitmask model:

* every listed 4-set is a hole lying inside `A = N⁺(66)` (`isHole_toFS`, `subset_A_of_mem_holes`);
* every hole is listed (`mem_holes_of_isHole`), by a scan of all `C(66, 4) = 720720`
  four-element vertex sets;
* hence `holes`, the set of listed holes, is exactly the set of holes (`mem_holes_iff`),
  and `holes.card = 330` (`holes_card`).
-/

namespace PaleyRepair

open List

/-- The vertices of `V` whose index occurs in the list `l`. -/
def toFS (l : List ℕ) : Finset V := Finset.univ.filter fun x => x.val ∈ l

@[simp] theorem mem_toFS {l : List ℕ} {x : V} : x ∈ toFS l ↔ x.val ∈ l := by
  simp [toFS]

theorem card_toFS {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ i ∈ l, i < 66) :
    (toFS l).card = l.length := by
  have h : (toFS l).map Fin.valEmbedding = l.toFinset := by
    ext i
    simp only [Finset.mem_map, mem_toFS, Fin.valEmbedding_apply, List.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hi
      exact ⟨⟨i, hlt i hi⟩, hi, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h, List.toFinset_card_of_nodup hnd]

/-- A hole of `T`: a 4-element vertex set with no common dominator. -/
def IsHole (H : Finset V) : Prop := H.card = 4 ∧ ∀ w, ∃ x ∈ H, ¬ T w x

/-- The holes of `T`, as increasing lists of vertex indices (generated externally and
re-checked below). -/
def holeLists : List (List ℕ) := [
  [0, 3, 5, 53], [0, 3, 13, 22], [0, 5, 8, 58], [0, 5, 18, 53], [0, 5, 20, 34], [0, 5, 25, 28],
  [0, 5, 53, 63], [0, 8, 13, 25], [0, 8, 14, 54], [0, 8, 22, 55], [0, 8, 32, 55], [0, 8, 55, 58],
  [0, 9, 14, 35], [0, 9, 36, 54], [0, 13, 14, 22], [0, 13, 14, 35], [0, 13, 25, 48], [0, 13, 35, 63],
  [0, 14, 20, 23], [0, 14, 25, 35], [0, 15, 20, 39], [0, 15, 23, 24], [0, 15, 23, 28], [0, 15, 36, 54],
  [0, 15, 38, 48], [0, 15, 48, 55], [0, 16, 34, 46], [0, 16, 36, 55], [0, 18, 38, 53], [0, 20, 23, 36],
  [0, 20, 34, 55], [0, 20, 35, 38], [0, 21, 28, 53], [0, 21, 39, 54], [0, 21, 48, 64], [0, 23, 24, 59],
  [0, 23, 59, 61], [0, 28, 53, 61], [0, 35, 38, 54], [0, 38, 46, 63], [3, 5, 16, 22], [3, 5, 16, 23],
  [3, 8, 14, 21], [3, 8, 14, 23], [3, 9, 16, 21], [3, 9, 18, 21], [3, 9, 36, 59], [3, 9, 39, 59],
  [3, 9, 54, 55], [3, 9, 55, 59], [3, 13, 16, 28], [3, 13, 18, 39], [3, 13, 18, 63], [3, 14, 15, 23],
  [3, 14, 20, 48], [3, 14, 23, 54], [3, 14, 46, 48], [3, 15, 24, 55], [3, 16, 25, 63], [3, 16, 28, 59],
  [3, 18, 20, 25], [3, 18, 35, 59], [3, 20, 58, 61], [3, 21, 53, 54], [3, 21, 61, 63], [3, 22, 24, 35],
  [3, 22, 34, 35], [3, 22, 35, 64], [3, 22, 61, 63], [3, 23, 34, 35], [3, 23, 36, 48], [3, 24, 55, 59],
  [3, 28, 32, 38], [3, 28, 32, 63], [3, 28, 38, 46], [3, 28, 48, 63], [3, 35, 36, 55], [3, 36, 55, 61],
  [5, 8, 13, 34], [5, 8, 35, 58], [5, 9, 15, 24], [5, 9, 15, 28], [5, 9, 20, 58], [5, 9, 22, 58],
  [5, 9, 24, 36], [5, 9, 28, 39], [5, 13, 32, 48], [5, 14, 16, 22], [5, 14, 16, 48], [5, 14, 21, 22],
  [5, 14, 22, 59], [5, 14, 32, 58], [5, 14, 32, 61], [5, 16, 21, 25], [5, 16, 21, 53], [5, 18, 35, 53],
  [5, 20, 28, 61], [5, 20, 59, 61], [5, 21, 35, 39], [5, 22, 53, 61], [5, 23, 35, 55], [5, 25, 28, 32],
  [5, 25, 54, 64], [5, 28, 38, 58], [5, 32, 46, 55], [5, 35, 46, 55], [5, 35, 48, 55], [5, 36, 39, 55],
  [5, 38, 61, 64], [5, 39, 55, 64], [8, 9, 14, 23], [8, 9, 14, 59], [8, 9, 15, 38], [8, 9, 24, 54],
  [8, 9, 25, 64], [8, 9, 34, 38], [8, 13, 28, 34], [8, 13, 32, 58], [8, 13, 34, 61], [8, 13, 53, 61],
  [8, 14, 54, 64], [8, 15, 16, 36], [8, 15, 20, 39], [8, 15, 25, 55], [8, 15, 54, 55], [8, 16, 21, 59],
  [8, 16, 35, 53], [8, 16, 36, 53], [8, 16, 39, 53], [8, 16, 59, 63], [8, 18, 20, 46], [8, 18, 34, 64],
  [8, 22, 25, 64], [8, 24, 25, 63], [8, 32, 38, 58], [8, 32, 53, 59], [8, 34, 46, 54], [8, 38, 48, 63],
  [8, 39, 55, 58], [8, 46, 53, 54], [9, 13, 15, 22], [9, 13, 18, 64], [9, 13, 24, 54], [9, 13, 25, 34],
  [9, 13, 32, 34], [9, 15, 24, 32], [9, 15, 24, 58], [9, 16, 38, 63], [9, 18, 20, 46], [9, 20, 23, 25],
  [9, 20, 25, 54], [9, 21, 25, 38], [9, 21, 58, 59], [9, 22, 23, 28], [9, 22, 23, 53], [9, 22, 23, 61],
  [9, 22, 53, 59], [9, 23, 34, 35], [9, 25, 38, 48], [9, 38, 48, 63], [13, 15, 22, 46], [13, 15, 28, 61],
  [13, 15, 38, 39], [13, 16, 18, 24], [13, 16, 18, 55], [13, 16, 18, 64], [13, 16, 20, 25], [13, 16, 21, 58],
  [13, 20, 25, 46], [13, 20, 36, 54], [13, 21, 46, 58], [13, 22, 23, 25], [13, 22, 32, 48], [13, 23, 32, 39],
  [13, 24, 34, 61], [13, 28, 58, 61], [13, 36, 46, 48], [13, 46, 53, 58], [13, 46, 58, 59], [13, 53, 55, 61],
  [14, 15, 18, 20], [14, 18, 20, 38], [14, 18, 24, 46], [14, 18, 35, 53], [14, 20, 61, 63], [14, 21, 34, 48],
  [14, 22, 32, 54], [14, 22, 46, 55], [14, 23, 24, 46], [14, 24, 28, 39], [14, 24, 28, 58], [14, 24, 32, 38],
  [14, 24, 38, 39], [14, 34, 53, 55], [14, 35, 38, 64], [14, 35, 46, 55], [14, 36, 61, 64], [14, 38, 46, 63],
  [14, 38, 48, 64], [15, 16, 34, 46], [15, 16, 59, 61], [15, 18, 22, 39], [15, 18, 28, 59], [15, 20, 35, 59],
  [15, 20, 46, 54], [15, 21, 48, 53], [15, 21, 48, 64], [15, 22, 32, 38], [15, 22, 32, 63], [15, 22, 38, 39],
  [15, 24, 46, 54], [15, 25, 38, 39], [15, 28, 35, 59], [15, 28, 59, 63], [15, 48, 54, 61], [15, 48, 54, 64],
  [15, 53, 59, 61], [16, 18, 34, 64], [16, 18, 36, 39], [16, 18, 53, 63], [16, 20, 58, 61], [16, 21, 34, 58],
  [16, 23, 34, 39], [16, 23, 38, 46], [16, 23, 46, 48], [16, 25, 35, 63], [16, 28, 32, 38], [16, 28, 36, 39],
  [16, 34, 46, 54], [16, 36, 53, 55], [16, 46, 54, 59], [18, 20, 25, 46], [18, 21, 54, 61], [18, 22, 35, 63],
  [18, 23, 36, 58], [18, 24, 36, 64], [18, 24, 59, 64], [18, 32, 35, 39], [18, 32, 39, 55], [18, 32, 53, 63],
  [18, 32, 54, 58], [18, 34, 36, 58], [18, 35, 58, 59], [18, 36, 46, 48], [18, 36, 48, 58], [18, 46, 61, 63],
  [18, 58, 61, 63], [20, 21, 36, 39], [20, 21, 48, 64], [20, 22, 36, 54], [20, 23, 24, 59], [20, 28, 34, 53],
  [20, 32, 36, 54], [20, 32, 54, 58], [20, 34, 38, 39], [20, 34, 38, 46], [20, 34, 53, 55], [20, 36, 38, 64],
  [20, 38, 58, 64], [20, 58, 61, 63], [21, 23, 34, 48], [21, 23, 46, 58], [21, 24, 25, 63], [21, 24, 63, 64],
  [21, 25, 32, 59], [21, 25, 36, 63], [21, 25, 55, 63], [21, 28, 32, 38], [21, 32, 59, 64], [21, 34, 35, 64],
  [21, 35, 39, 63], [21, 35, 54, 61], [21, 36, 39, 61], [21, 39, 54, 61], [21, 53, 54, 59], [21, 58, 59, 61],
  [22, 23, 25, 58], [22, 23, 53, 64], [22, 24, 53, 59], [22, 25, 32, 54], [22, 25, 34, 35], [22, 28, 46, 58],
  [22, 32, 46, 58], [22, 35, 36, 63], [22, 36, 48, 58], [22, 53, 54, 61], [23, 24, 34, 39], [23, 24, 38, 59],
  [23, 25, 39, 48], [23, 32, 39, 63], [23, 34, 59, 64], [23, 36, 48, 64], [23, 39, 48, 63], [23, 46, 59, 64],
  [23, 55, 61, 64], [24, 28, 34, 36], [24, 28, 36, 55], [24, 28, 39, 46], [24, 28, 39, 48], [24, 34, 48, 53],
  [24, 34, 53, 64], [24, 35, 36, 58], [24, 39, 55, 63], [24, 53, 55, 63], [24, 54, 63, 64], [24, 55, 61, 64],
  [25, 28, 36, 61], [25, 28, 54, 61], [25, 28, 54, 64], [25, 28, 55, 64], [25, 32, 48, 53], [25, 32, 48, 59],
  [25, 32, 48, 61], [25, 54, 58, 64], [28, 32, 53, 59], [28, 35, 39, 59], [28, 38, 53, 58], [32, 34, 39, 63],
  [32, 34, 48, 59], [32, 35, 36, 54], [32, 39, 63, 64], [34, 35, 55, 64], [34, 38, 53, 55], [34, 46, 48, 55],
  [35, 36, 39, 58], [35, 38, 39, 59], [36, 38, 61, 64], [36, 46, 61, 64], [38, 48, 54, 63], [46, 48, 55, 63]]

theorem holeLists_length : holeLists.length = 330 := by decide +kernel

theorem holeLists_nodup : holeLists.Nodup := by decide +kernel

/-- Bits `0, …, 65` set. -/
def full66 : ℕ := 2 ^ 66 - 1

theorem testBit_full66 (w : ℕ) : full66.testBit w = decide (w < 66) :=
  Nat.testBit_two_pow_sub_one 66 w

/-- Common dominators of the vertices in `l`, as a mask. -/
def andMasks (l : List ℕ) : ℕ := (l.map inT).foldl (· &&& ·) full66

/-- A listed hole is an increasing 4-list of vertices of `A` with no common dominator. -/
def validHole (l : List ℕ) : Bool :=
  (l.length == 4) && decide (l.Pairwise (· < ·)) &&
    l.all (fun i => decide (i < 66) && maskA.testBit i) && (andMasks l == 0)

theorem holeLists_valid : allL validHole holeLists = true := by decide +kernel

/-- The holes, as a set of vertex sets. -/
def holes : Finset (Finset V) := (holeLists.map toFS).toFinset

theorem mem_holes {H : Finset V} : H ∈ holes ↔ ∃ l ∈ holeLists, toFS l = H := by
  simp [holes]

theorem validHole_spec {l : List ℕ} (h : validHole l = true) :
    l.length = 4 ∧ l.Pairwise (· < ·) ∧ (∀ i ∈ l, i < 66 ∧ maskA.testBit i = true) ∧
      andMasks l = 0 := by
  simp only [validHole, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
    at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem testBit_andMasks (l : List ℕ) (w : V) :
    (andMasks l).testBit w.val = true ↔ ∀ i ∈ l, (inT i).testBit w.val = true := by
  unfold andMasks
  rw [testBit_foldl_and]
  simp [testBit_full66, List.all_eq_true]

theorem isHole_toFS {l : List ℕ} (hl : l ∈ holeLists) : IsHole (toFS l) := by
  obtain ⟨hlen, hpw, hA, hand⟩ := validHole_spec ((allL_iff _ _).1 holeLists_valid l hl)
  refine ⟨?_, fun w => ?_⟩
  · rw [card_toFS (hpw.imp ne_of_lt) (fun i hi => (hA i hi).1), hlen]
  · by_contra hcon
    push Not at hcon
    have h := (testBit_andMasks l w).2 fun i hi =>
      hcon ⟨i, (hA i hi).1⟩ (by simpa using hi)
    rw [hand] at h
    simp at h

theorem subset_A_of_mem_holes {H : Finset V} (hH : H ∈ holes) : ∀ x ∈ H, InA x := by
  obtain ⟨l, hl, rfl⟩ := mem_holes.1 hH
  obtain ⟨-, -, hA, -⟩ := validHole_spec ((allL_iff _ _).1 holeLists_valid l hl)
  intro x hx
  exact (hA x.val (mem_toFS.1 hx)).2

theorem isHole_of_mem_holes {H : Finset V} (hH : H ∈ holes) : IsHole H := by
  obtain ⟨l, hl, rfl⟩ := mem_holes.1 hH
  exact isHole_toFS hl

/-! ### Completeness: every hole is listed -/

/-- Vertices with their in-neighbourhood masks. -/
def msT : List (ℕ × ℕ) := (List.range 66).map fun i => (i, inT i)

/-- Accumulate the common-dominator mask and the (reversed) list of vertices. -/
def holeStep (acc : ℕ × List ℕ) (x : ℕ × ℕ) : ℕ × List ℕ := (acc.1 &&& x.2, x.1 :: acc.2)

/-- A 4-set either has a common dominator or is one of the listed holes. -/
def holeTest (acc : ℕ × List ℕ) : Bool := (acc.1 != 0) || decide (acc.2.reverse ∈ holeLists)

/-- The check for the 4-sets whose smallest vertex is `i`. -/
noncomputable def holesFrom (i : ℕ) : Bool :=
  allSubF holeStep holeTest 3 (holeStep (full66, []) (msT.getD i (0, 0))) (msT.drop (i + 1))

theorem holesFrom_chunk0 : allL holesFrom (List.range' 0 2) = true := by
  decide +kernel

theorem holesFrom_chunk1 : allL holesFrom (List.range' 2 2) = true := by
  decide +kernel

theorem holesFrom_chunk2 : allL holesFrom (List.range' 4 2) = true := by
  decide +kernel

theorem holesFrom_chunk3 : allL holesFrom (List.range' 6 3) = true := by
  decide +kernel

theorem holesFrom_chunk4 : allL holesFrom (List.range' 9 3) = true := by
  decide +kernel

theorem holesFrom_chunk5 : allL holesFrom (List.range' 12 4) = true := by
  decide +kernel

theorem holesFrom_chunk6 : allL holesFrom (List.range' 16 6) = true := by
  decide +kernel

theorem holesFrom_chunk7 : allL holesFrom (List.range' 22 12) = true := by
  decide +kernel

theorem holesFrom_chunk8 : allL holesFrom (List.range' 34 32) = true := by
  decide +kernel

theorem holesFrom_all : ∀ i < 66, holesFrom i = true := by
  intro i hi
  rcases (by omega : (0 ≤ i ∧ i < 2) ∨ (2 ≤ i ∧ i < 4) ∨ (4 ≤ i ∧ i < 6) ∨ (6 ≤ i ∧ i < 9) ∨ (9 ≤ i ∧ i < 12) ∨ (12 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 22) ∨ (22 ≤ i ∧ i < 34) ∨ (34 ≤ i ∧ i < 66)) with h | h | h | h | h | h | h | h | h
  · exact allL_range'_of holesFrom_chunk0 h.1 h.2
  · exact allL_range'_of holesFrom_chunk1 h.1 h.2
  · exact allL_range'_of holesFrom_chunk2 h.1 h.2
  · exact allL_range'_of holesFrom_chunk3 h.1 h.2
  · exact allL_range'_of holesFrom_chunk4 h.1 h.2
  · exact allL_range'_of holesFrom_chunk5 h.1 h.2
  · exact allL_range'_of holesFrom_chunk6 h.1 h.2
  · exact allL_range'_of holesFrom_chunk7 h.1 h.2
  · exact allL_range'_of holesFrom_chunk8 h.1 h.2

theorem msT_length : msT.length = 66 := by simp [msT]

/-- Kernel check over all `C(66, 4) = 720720` four-element vertex sets, in nine pieces. -/
theorem holes_complete_check : allSubF holeStep holeTest 4 (full66, []) msT = true :=
  (allSubF_succ_iff_getD holeStep holeTest 3 (full66, []) msT (0, 0)).2
    fun i hi => holesFrom_all i (msT_length ▸ hi)

theorem foldl_holeStep (s : List ℕ) (m : ℕ) (r : List ℕ) :
    (s.map fun i => (i, inT i)).foldl holeStep (m, r) =
      ((s.map inT).foldl (· &&& ·) m, s.reverse ++ r) := by
  induction s generalizing m r with
  | nil => simp
  | cons a s ih => simp [holeStep, ih]

theorem mem_holes_of_isHole {H : Finset V} (hH : IsHole H) : H ∈ holes := by
  set s := (H.image Fin.val).sort (· ≤ ·) with hs
  have hlt : ∀ x ∈ H.image Fin.val, x < 66 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact y.isLt
  have hlen : s.length = 4 := by
    rw [hs, Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective, hH.1]
  have hsub : s.map (fun i => (i, inT i)) <+ msT := (sort_sublist_range hlt).map _
  have hP := (allSubF_iff holeStep holeTest 4 (full66, []) msT).1 holes_complete_check _ hsub
    (by simp [hlen])
  rw [foldl_holeStep] at hP
  simp only [holeTest, List.append_nil, List.reverse_reverse, Bool.or_eq_true, bne_iff_ne,
    ne_eq, decide_eq_true_eq] at hP
  have hmemS : ∀ x : V, x.val ∈ s ↔ x ∈ H := by
    intro x
    rw [hs, Finset.mem_sort, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rwa [← Fin.ext hxy]
    · intro hx
      exact ⟨x, hx, rfl⟩
  rcases hP with hne | hmem
  · exfalso
    obtain ⟨w, hw⟩ := exists_testBit_of_ne_zero' hne
    rw [testBit_foldl_and, Bool.and_eq_true, List.all_eq_true] at hw
    have hw66 : w < 66 := by simpa [testBit_full66] using hw.1
    obtain ⟨x, hx, hnt⟩ := hH.2 ⟨w, hw66⟩
    exact hnt (hw.2 _ (List.mem_map_of_mem ((hmemS x).2 hx)))
  · rw [mem_holes]
    refine ⟨s, hmem, ?_⟩
    ext x
    rw [mem_toFS, hmemS]

theorem mem_holes_iff {H : Finset V} : H ∈ holes ↔ IsHole H :=
  ⟨isHole_of_mem_holes, mem_holes_of_isHole⟩

theorem toFS_injOn : ∀ l₁ ∈ holeLists, ∀ l₂ ∈ holeLists, toFS l₁ = toFS l₂ → l₁ = l₂ := by
  intro l₁ h₁ l₂ h₂ heq
  obtain ⟨-, hp₁, hA₁, -⟩ := validHole_spec ((allL_iff _ _).1 holeLists_valid l₁ h₁)
  obtain ⟨-, hp₂, hA₂, -⟩ := validHole_spec ((allL_iff _ _).1 holeLists_valid l₂ h₂)
  have hmem : ∀ i, i ∈ l₁ ↔ i ∈ l₂ := by
    intro i
    constructor
    · intro hi
      have := mem_toFS.2 (show (⟨i, (hA₁ i hi).1⟩ : V).val ∈ l₁ from hi)
      rw [heq] at this
      exact mem_toFS.1 this
    · intro hi
      have := mem_toFS.2 (show (⟨i, (hA₂ i hi).1⟩ : V).val ∈ l₂ from hi)
      rw [← heq] at this
      exact mem_toFS.1 this
  exact List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hp₁.imp le_of_lt) (hp₂.imp le_of_lt)
    ((List.perm_ext_iff_of_nodup (hp₁.imp ne_of_lt) (hp₂.imp ne_of_lt)).2 hmem)

/-- **`T` has exactly 330 holes.** -/
theorem holes_card : holes.card = 330 := by
  rw [holes, List.toFinset_card_of_nodup (List.Nodup.map_on toFS_injOn holeLists_nodup),
    List.length_map, holeLists_length]

end PaleyRepair

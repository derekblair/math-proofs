import Mathproofs.Combinatorics.TernaryFourBallReduction

/-!
# A kernel-checkable certificate format for the four-ball criterion

`no_cover_of_fine_bound` needs one inequality per profile of six finest-column
multiplicities. This file turns those inequalities into Boolean checks that the kernel can
evaluate with `decide +kernel`.

* `evalSix` runs the packed evaluator of `TernaryPackedBox` over a profile, one column
  type after another. `evalSix_mass` identifies the residue of its value with the
  outside count.
* `checkAB n L β cap a b` checks every profile that starts with multiplicities `a, b`
  (a row), and `checkABC` every profile that starts with `a, b, c` (a cell). A shard is
  a run of consecutive rows (`checkABs`) or of consecutive cells in one row (`checkCs`).
  Certificates are split into shards so that each kernel check stays small.
* `CellsUpTo`, `RowsUpTo` and `AllRows` collect the shards. `no_cover_of_rows` is the
  final criterion.

Nothing here is specific to a dimension. Instances live in separate certificate modules.
-/

namespace FourBall
open TernaryCover HammingCover PackedBox

/-! ## Packed evaluation of a profile -/

/-- `m` packed columns of one finest type. -/
def pw (β : Nat) (c : Vec 4) (f : Fine) : Nat → Nat → Nat
  | 0, x => x
  | m+1, x => pw β c f m (pstep β c (fineStep f .a) (fineStep f .b) (fineStep f .c) x)

theorem prun_replicate_append (β : Nat) (c : Vec 4) (f : Fine) (rest : List Fine) (m : Nat) :
    ∀ x, prun β c fineStep (List.replicate m f ++ rest) x =
      prun β c fineStep rest (pw β c f m x) := by
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    rw [List.replicate_succ, List.cons_append]
    exact ih (pstep β c (fineStep f .a) (fineStep f .b) (fineStep f .c) x)

theorem prun_replicate (β : Nat) (c : Vec 4) (f : Fine) (m x : Nat) :
    prun β c fineStep (List.replicate m f) x = pw β c f m x := by
  have h := prun_replicate_append β c f [] m x
  rw [List.append_nil] at h
  exact h

/-- The packed evaluator over the grouped columns of a profile. The multiplicities are
separate arguments, so profiles with a common prefix share their partial runs in the
kernel's cache. -/
def evalSix (β : Nat) (c : Vec 4) (m12 m13 m23 m14 m24 m34 : Nat) : Nat :=
  pw β c .p34 m34 (pw β c .p24 m24 (pw β c .p14 m14
    (pw β c .p23 m23 (pw β c .p13 m13 (pw β c .p12 m12 1)))))

theorem prun_blocks (β : Nat) (c : Vec 4) (m12 m13 m23 m14 m24 m34 : Nat) :
    prun β c fineStep (blocks (m12, m13, m23, m14, m24, m34)) 1 =
      evalSix β c m12 m13 m23 m14 m24 m34 := by
  simp only [blocks, List.append_assoc, prun_replicate_append, prun_replicate]
  rfl

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by
  cases b <;> decide

theorem bump_fineStep (f : Fine) (d : Digit) : Bump (fineStep f d) := by
  intro i
  exact Fin.cases (bit_le_one _) (fun i => Fin.cases (bit_le_one _) (fun i =>
    Fin.cases (bit_le_one _) (fun _ => bit_le_one _) i) i) i

theorem length_blocks (p : Profile) : (blocks p).length = p.total := by
  obtain ⟨m12, m13, m23, m14, m24, m34⟩ := p
  simp only [blocks, List.length_append, List.length_replicate, Profile.total]

/-- The residue of `evalSix` is the outside count of the profile. -/
theorem evalSix_mass {β n L : Nat} (hβ : 0 < β)
    (hnd : increasing (boxIdx (caps n L)) = true) (h3 : 3^n < 2^β - 1)
    (m12 m13 m23 m14 m24 m34 : Nat) (hp : m12 + m13 + m23 + m14 + m24 + m34 = n) :
    evalSix β (caps n L) m12 m13 m23 m14 m24 m34 % (2^β - 1) =
      mass fineStep (inBox (caps n L)) (blocks (m12, m13, m23, m14, m24, m34))
        (fun _ => 0) := by
  rw [← prun_blocks]
  have hnd' : (boxAddrs (caps n L)).Nodup := by
    rw [boxAddrs_eq_boxIdx]
    exact nodup_of_increasing _ hnd
  have hlen : (blocks (m12, m13, m23, m14, m24, m34)).length = n := by
    rw [length_blocks]
    exact hp
  exact prun_mass hβ hnd' fineStep bump_fineStep _ (by rw [hlen]; exact h3)

/-! ## Boolean checks -/

/-- The profile `(a, b, c, d, e, n-a-b-c-d-e)` leaves more than `cap` words outside. -/
def leafOK (n L β cap a b c d e : Nat) : Bool :=
  decide (cap < evalSix β (caps n L) a b c d e (n - a - b - c - d - e) % (2^β - 1))

/-- Every profile with leading multiplicities `a, b, c` (a *cell*). -/
def checkABC (n L β cap a b c : Nat) : Bool :=
  (List.range (n - a - b - c + 1)).all fun d =>
    (List.range (n - a - b - c - d + 1)).all fun e => leafOK n L β cap a b c d e

/-- Every profile with leading multiplicities `a, b` (a *row*). -/
def checkAB (n L β cap a b : Nat) : Bool :=
  (List.range (n - a - b + 1)).all fun c => checkABC n L β cap a b c

/-- The cells `c, c+1, …, c+k-1` of row `(a, b)`. -/
def checkCs (n L β cap a b c k : Nat) : Bool :=
  (List.range k).all fun j => checkABC n L β cap a b (c + j)

/-- The rows `b, b+1, …, b+k-1` of `checkAB`. -/
def checkABs (n L β cap a b k : Nat) : Bool :=
  (List.range k).all fun j => checkAB n L β cap a (b + j)

theorem checkAB_sound {n L β cap a b : Nat} (h : checkAB n L β cap a b = true)
    (c d e f : Nat) (hsum : a + b + c + d + e + f = n) :
    cap < evalSix β (caps n L) a b c d e f % (2^β - 1) := by
  simp only [checkAB, checkABC, List.all_eq_true, List.mem_range] at h
  have hleaf := h c (by omega) d (by omega) e (by omega)
  simp only [leafOK, decide_eq_true_eq] at hleaf
  have hf : f = n - a - b - c - d - e := by omega
  rw [hf]
  exact hleaf

/-! ## Collecting shards

A shard is either a run of whole rows (`checkABs`) or a run of cells inside one row
(`checkCs`). -/

/-- Cells `0 ≤ c < m` of row `(a, b)` are certified. -/
def CellsUpTo (n L β cap a b m : Nat) : Prop := ∀ c < m, checkABC n L β cap a b c = true

theorem cellsUpTo_zero (n L β cap a b : Nat) : CellsUpTo n L β cap a b 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem cellsUpTo_shard {n L β cap a b c k : Nat} (h : CellsUpTo n L β cap a b c)
    (hs : checkCs n L β cap a b c k = true) : CellsUpTo n L β cap a b (c + k) := by
  intro c' hc'
  by_cases hlt : c' < c
  · exact h c' hlt
  · simp only [checkCs, List.all_eq_true, List.mem_range] at hs
    have e := hs (c' - c) (by omega)
    rw [show c + (c' - c) = c' by omega] at e
    exact e

theorem checkAB_of_cells {n L β cap a b : Nat}
    (h : CellsUpTo n L β cap a b (n - a - b + 1)) : checkAB n L β cap a b = true := by
  simp only [checkAB, List.all_eq_true, List.mem_range]
  exact h

/-- Rows `0 ≤ b < m` of leading multiplicity `a` are certified. -/
def RowsUpTo (n L β cap a m : Nat) : Prop := ∀ b < m, checkAB n L β cap a b = true

theorem rowsUpTo_zero (n L β cap a : Nat) : RowsUpTo n L β cap a 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem rowsUpTo_shard {n L β cap a b k : Nat} (h : RowsUpTo n L β cap a b)
    (hs : checkABs n L β cap a b k = true) : RowsUpTo n L β cap a (b + k) := by
  intro b' hb'
  by_cases hlt : b' < b
  · exact h b' hlt
  · simp only [checkABs, List.all_eq_true, List.mem_range] at hs
    have e := hs (b' - b) (by omega)
    rw [show b + (b' - b) = b' by omega] at e
    exact e

theorem rowsUpTo_succ {n L β cap a b : Nat} (h : RowsUpTo n L β cap a b)
    (hb : checkAB n L β cap a b = true) : RowsUpTo n L β cap a (b + 1) := by
  intro b' hb'
  by_cases hlt : b' < b
  · exact h b' hlt
  · rw [show b' = b by omega]
    exact hb

/-- Leading multiplicities `0 ≤ a < m` are certified. -/
def AllRows (n L β cap m : Nat) : Prop := ∀ a < m, RowsUpTo n L β cap a (n - a + 1)

theorem allRows_zero (n L β cap : Nat) : AllRows n L β cap 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem allRows_succ {n L β cap m : Nat} (h : AllRows n L β cap m)
    (hm : RowsUpTo n L β cap m (n - m + 1)) : AllRows n L β cap (m + 1) := by
  intro a ha
  by_cases hlt : a < m
  · exact h a hlt
  · rw [show a = m by omega]
    exact hm

/-! ## The criterion -/

/-- **Certified four-ball criterion.** -/
theorem no_cover_of_rows {n L β cap : Nat} (hL : 4 ≤ L) (hLn : L ≤ n) (hβ : 0 < β)
    (hnd : increasing (boxIdx (caps n L)) = true) (h3 : 3^n < 2^β - 1)
    (hcap : (ballSlice n 0 (L-4)).sum ≤ cap) (hrows : AllRows n L β cap (n + 1)) :
    ¬ HasHammingBurningCover n L := by
  apply no_cover_of_fine_bound n L hL hLn
  rintro ⟨a, b, c, d, e, f⟩ hp
  rw [← evalSix_mass hβ hnd h3 a b c d e f hp]
  simp only [Profile.total] at hp
  exact Nat.lt_of_le_of_lt hcap
    (checkAB_sound (hrows a (by omega) b (by omega)) c d e f hp)

end FourBall

#print axioms FourBall.evalSix_mass
#print axioms FourBall.no_cover_of_rows

import MathProofs.Erdos86.Barriers.CompleteBlocks

/-!
# Square-free affine seeds

Facts about an arbitrary square-free affine seed `S = S(a, b)`, shared by the proofs of PROOF.md's
unnumbered theorem on square-free affine seeds without deletions (`Theorem5`) and of PROOF.md
Theorem 6. Write `f_j(x) = b_j + Σ_{k ∈ x} a_{jk}` and `m = 2^{n-1}`.

* Zero diagonal (`affineSeed_zeroDiag`): the seed evaluates `f_i` only at lower endpoints
  `x ∌ i`, so the diagonal of `a` never enters it, and `a` may be taken with zero diagonal.
* Constant directions: call `i` constant when no `j` has `a_{ij} = 1` (`outNbrs a i = ∅`), so that
  `f_i ≡ b_i`. A constant direction is empty (`b_i = 0`) or full (`b_i = 1`). The empty ones are
  the identically empty directions of the seed (`emptyDirections_affineSeed`), the notes' `k₀`; a
  square-free seed has at most one full direction (`card_full_le_one`).
* Asymmetric out-neighbours (`asymOut a i`): the `j` with `a_{ij} = 1` and `a_{ji} = 0`.
* Complements (`add_eq_one_of_squareFree`): if `i ≠ j` are non-constant and
  `a_{ij} = a_{ji} = 0`, then `f_i + f_j ≡ 1`. Neither form depends on bits `i` and `j`, so where
  both equal one the `(i, j)`-square is full; and if both vanished at `x`, flipping bits `p` and
  `q` with `a_{ip} = a_{jq} = 1` would reach a point where both equal one.
* Additions at a vertex (`not_unlinked_at_vertex`): so two added edges at a common vertex, in
  non-constant directions `i ≠ j`, cannot have `a_{ij} = a_{ji} = 0`: one of them is a seed edge.
* Additions in constant directions (`card_sdiff_le`): full directions have none, and each empty
  direction at most `m`, so `|G \ S| ≤ A + k₀ m`, where `A` counts the additions in non-constant
  directions.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace SquareFreeAffine

open TransitiveExact TournamentCounting BlockingSquares CompleteBlocks

variable {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}

/-! ### The diagonal -/

/-- The matrix `a` with its diagonal set to zero. -/
def zeroDiag (a : Fin n → Fin n → ZMod 2) : Fin n → Fin n → ZMod 2 :=
  fun i j => if i = j then 0 else a i j

/-- `zeroDiag a` has zero diagonal. -/
theorem zeroDiag_self (a : Fin n → Fin n → ZMod 2) (k : Fin n) : zeroDiag a k k = 0 := by
  simp [zeroDiag]

/-- The diagonal of `a` does not enter the seed. -/
theorem affineSeed_zeroDiag (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) :
    affineSeed (zeroDiag a) b = affineSeed a b := by
  ext ⟨i, x⟩
  rw [mem_affineSeed, mem_affineSeed]
  refine and_congr_right fun hix => ?_
  have h : linForm (zeroDiag a i) x = linForm (a i) x := by
    refine sum_congr rfl fun k hk => ?_
    have hik : i ≠ k := fun h => hix (h ▸ hk)
    simp [zeroDiag, hik]
  rw [h]

/-! ### Constant directions -/

/-- The non-constant directions: those `i` with some `j`, `a_{ij} = 1`. -/
def nonconstDirs (a : Fin n → Fin n → ZMod 2) : Finset (Fin n) :=
  univ.filter fun i => outNbrs a i ≠ ∅

/-- `i` is non-constant when some `j` has `a_{ij} = 1`. -/
theorem mem_nonconstDirs {i : Fin n} : i ∈ nonconstDirs a ↔ outNbrs a i ≠ ∅ := by
  simp [nonconstDirs]

/-- A non-constant direction `i` has some `j ≠ i` with `a_{ij} = 1`. -/
theorem exists_eq_one_of_ne_empty (hdiag : ∀ k, a k k = 0) {i : Fin n} (hi : outNbrs a i ≠ ∅) :
    ∃ j, a i j = 1 ∧ i ≠ j := by
  obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hi
  have hij := mem_outNbrs.1 hj
  refine ⟨j, hij, ?_⟩
  rintro rfl
  rw [hdiag i] at hij
  exact absurd hij (by decide)

/-- With zero diagonal, the identically empty directions of the seed are the constant directions
with `b_i = 0`. -/
theorem emptyDirections_affineSeed (hdiag : ∀ k, a k k = 0) (b : Fin n → ZMod 2) :
    emptyDirections (affineSeed a b) = univ.filter fun i => outNbrs a i = ∅ ∧ b i = 0 := by
  ext i
  simp only [emptyDirections, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_cases hi : outNbrs a i = ∅
    · refine ⟨hi, zmod2_eq_zero_of_ne_one fun hb => h ∅ ?_⟩
      rw [mem_affineSeed, linForm_eq_zero_of_outNbrs_eq_empty hi, hb, add_zero]
      exact ⟨notMem_empty i, rfl⟩
    · exfalso
      obtain ⟨j, hij, hne⟩ := exists_eq_one_of_ne_empty hdiag hi
      have h2 := two_mul_card_dir_seed (a := a) b hij hne
      have h0 : (univ.filter fun x : Finset (Fin n) => (i, x) ∈ affineSeed a b) = ∅ :=
        filter_eq_empty_iff.2 fun x _ => h x
      rw [h0, card_empty] at h2
      have hpos : 0 < 2 ^ (n - 1) := by positivity
      omega
  · rintro ⟨hi, hb⟩ x hx
    rw [mem_affineSeed, linForm_eq_zero_of_outNbrs_eq_empty hi, hb] at hx
    exact absurd hx.2 (by decide)

/-- A full direction carries every edge of its direction. -/
theorem mem_affineSeed_of_full {i : Fin n} (hi : outNbrs a i = ∅) (hb : b i = 1)
    {x : Finset (Fin n)} (hx : i ∉ x) : (i, x) ∈ affineSeed a b := by
  rw [mem_affineSeed, linForm_eq_zero_of_outNbrs_eq_empty hi, hb, add_zero]
  exact ⟨hx, rfl⟩

/-- A square-free seed has at most one full direction: two would span a full square. -/
theorem card_full_le_one (hsf : SquareFree (affineSeed a b)) :
    (univ.filter fun i => outNbrs a i = ∅ ∧ b i = 1).card ≤ 1 := by
  refine card_le_one.2 fun i hi j hj => ?_
  by_contra hne
  rw [mem_filter] at hi hj
  apply hsf i j ∅ hne (notMem_empty i) (notMem_empty j)
  refine ⟨mem_affineSeed_of_full hi.2.1 hi.2.2 (notMem_empty i),
    mem_affineSeed_of_full hj.2.1 hj.2.2 (notMem_empty j),
    mem_affineSeed_of_full hj.2.1 hj.2.2 ?_, mem_affineSeed_of_full hi.2.1 hi.2.2 ?_⟩
  · rw [mem_insert]
    rintro (h | h)
    · exact hne h.symm
    · exact notMem_empty j h
  · rw [mem_insert]
    rintro (h | h)
    · exact hne h
    · exact notMem_empty i h

/-! ### Asymmetric out-neighbours and complements -/

/-- The asymmetric out-neighbours of `i`: the directions `j` with `a_{ij} = 1` and
`a_{ji} = 0`. -/
def asymOut (a : Fin n → Fin n → ZMod 2) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => a i j = 1 ∧ a j i = 0

/-- `j` is an asymmetric out-neighbour of `i` when `a_{ij} = 1` and `a_{ji} = 0`. -/
theorem mem_asymOut {i j : Fin n} : j ∈ asymOut a i ↔ a i j = 1 ∧ a j i = 0 := by
  simp [asymOut]

/-- **Complements.** In a square-free seed, non-constant directions `i ≠ j` with
`a_{ij} = a_{ji} = 0` have complementary forms: `f_i + f_j ≡ 1`. -/
theorem add_eq_one_of_squareFree (hdiag : ∀ k, a k k = 0) (hsf : SquareFree (affineSeed a b))
    {i j : Fin n} (hij : i ≠ j) (h1 : a i j = 0) (h2 : a j i = 0) (hi : outNbrs a i ≠ ∅)
    (hj : outNbrs a j ≠ ∅) (x : Finset (Fin n)) :
    (b i + linForm (a i) x) + (b j + linForm (a j) x) = 1 := by
  -- The two forms are never both one: that would make the `(i, j)`-square full.
  have hboth : ∀ y : Finset (Fin n),
      ¬ (b i + linForm (a i) y = 1 ∧ b j + linForm (a j) y = 1) := by
    rintro y ⟨hy1, hy2⟩
    set z := (y.erase i).erase j with hz
    have hfi : linForm (a i) z = linForm (a i) y := by
      rw [hz, linForm_erase_of_eq_zero h1, linForm_erase_of_eq_zero (hdiag i)]
    have hfj : linForm (a j) z = linForm (a j) y := by
      rw [hz, linForm_erase_of_eq_zero (hdiag j), linForm_erase_of_eq_zero h2]
    have hiz : i ∉ z := fun h => notMem_erase i y (mem_of_mem_erase h)
    have hjz : j ∉ z := notMem_erase j _
    apply hsf i j z hij hiz hjz
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_affineSeed, hfi]
      exact ⟨hiz, hy1⟩
    · rw [mem_affineSeed, hfj]
      exact ⟨hjz, hy2⟩
    · rw [mem_affineSeed, linForm_insert _ hiz, h2, add_zero, hfj]
      refine ⟨?_, hy2⟩
      rw [mem_insert]
      rintro (h | h)
      · exact hij h.symm
      · exact hjz h
    · rw [mem_affineSeed, linForm_insert _ hjz, h1, add_zero, hfi]
      refine ⟨?_, hy1⟩
      rw [mem_insert]
      rintro (h | h)
      · exact hij h
      · exact hiz h
  -- Nor are they both zero: flipping bits `p`, `q` with `a_{ip} = a_{jq} = 1` would make both one.
  have hzero : ¬ (b i + linForm (a i) x = 0 ∧ b j + linForm (a j) x = 0) := by
    rintro ⟨hx1, hx2⟩
    obtain ⟨p, hp, -⟩ := exists_eq_one_of_ne_empty hdiag hi
    obtain ⟨q, hq, -⟩ := exists_eq_one_of_ne_empty hdiag hj
    have hjp : a j p = 0 := by
      have h := hboth (flipCoord p x)
      rw [linForm_flip, linForm_flip, ← add_assoc, ← add_assoc, hx1, hx2, hp] at h
      exact zmod2_eq_zero_of_ne_one fun h' => h ⟨by decide, by rw [h']; decide⟩
    have hiq : a i q = 0 := by
      have h := hboth (flipCoord q x)
      rw [linForm_flip, linForm_flip, ← add_assoc, ← add_assoc, hx1, hx2, hq] at h
      exact zmod2_eq_zero_of_ne_one fun h' => h ⟨by rw [h']; decide, by decide⟩
    apply hboth (flipCoord p (flipCoord q x))
    rw [linForm_flip, linForm_flip, linForm_flip, linForm_flip, ← add_assoc, ← add_assoc,
      ← add_assoc, ← add_assoc, hx1, hx2, hiq, hp, hq, hjp]
    exact ⟨by decide, by decide⟩
  rcases zmod2_cases (b i + linForm (a i) x) with h | h <;>
    rcases zmod2_cases (b j + linForm (a j) x) with h' | h'
  · exact absurd ⟨h, h'⟩ hzero
  · rw [h, h']
    decide
  · rw [h, h']
    decide
  · exact absurd ⟨h, h'⟩ (hboth x)

/-- A non-seed edge `(i, v \ {i})` has `f_i(v) = 0`, as `a_{ii} = 0`. -/
theorem eq_zero_of_notMem (hdiag : ∀ k, a k k = 0) {i : Fin n} {v : Finset (Fin n)}
    (h : (i, v.erase i) ∉ affineSeed a b) : b i + linForm (a i) v = 0 := by
  rw [mem_affineSeed, linForm_erase_of_eq_zero (hdiag i)] at h
  exact zmod2_eq_zero_of_ne_one fun h' => h ⟨notMem_erase i v, h'⟩

/-- **Unlinked additions.** Two added edges at a common vertex `v`, in non-constant directions
`i ≠ j` with `a_{ij} = a_{ji} = 0`, are impossible: their forms are complementary at `v`, so one
of the two edges is a seed edge. -/
theorem not_unlinked_at_vertex (hdiag : ∀ k, a k k = 0) (hsf : SquareFree (affineSeed a b))
    {i j : Fin n} (hij : i ≠ j) (h1 : a i j = 0) (h2 : a j i = 0) (hi : outNbrs a i ≠ ∅)
    (hj : outNbrs a j ≠ ∅) {v : Finset (Fin n)} (hvi : (i, v.erase i) ∉ affineSeed a b)
    (hvj : (j, v.erase j) ∉ affineSeed a b) : False := by
  have hc := add_eq_one_of_squareFree hdiag hsf hij h1 h2 hi hj v
  rw [eq_zero_of_notMem hdiag hvi, eq_zero_of_notMem hdiag hvj] at hc
  exact absurd hc (by decide)

/-! ### Additions in constant directions -/

/-- **Additions in constant directions.** If `G ⊆ Q_n`, then `|G \ S| ≤ A + k₀ 2^{n-1}`, where
`A` counts the additions in non-constant directions and `k₀` the constant directions with
`b_i = 0`: a full direction has no additions. -/
theorem card_sdiff_le {G : Finset (Fin n × Finset (Fin n))} (hG : G ⊆ cubeEdges n) :
    (G \ affineSeed a b).card ≤ (addedIn a b (nonconstDirs a) G).card +
      (univ.filter fun i => outNbrs a i = ∅ ∧ b i = 0).card * 2 ^ (n - 1) := by
  set Z := univ.filter fun i : Fin n => outNbrs a i = ∅ ∧ b i = 0 with hZ
  have hsplit := card_filter_add_card_filter_not (s := G \ affineSeed a b)
    (fun e => e.1 ∈ nonconstDirs a)
  have hconst : ((G \ affineSeed a b).filter fun e => e.1 ∉ nonconstDirs a) ⊆
      G.filter fun e => e.1 ∈ Z := by
    intro e he
    rw [mem_filter, mem_sdiff, mem_nonconstDirs, not_not] at he
    obtain ⟨⟨heG, heS⟩, hc⟩ := he
    refine mem_filter.2 ⟨heG, mem_filter.2 ⟨mem_univ _, hc, ?_⟩⟩
    refine zmod2_eq_zero_of_ne_one fun hb => heS ?_
    exact mem_affineSeed_of_full hc hb (mem_cubeEdges.1 (hG heG))
  have hZcard : (G.filter fun e => e.1 ∈ Z).card ≤ Z.card * 2 ^ (n - 1) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Z)
      fun e he => mem_coe.2 (mem_filter.1 he).2]
    calc ∑ i ∈ Z, ((G.filter fun e => e.1 ∈ Z).filter fun e => e.1 = i).card
        ≤ ∑ _i ∈ Z, 2 ^ (n - 1) :=
          sum_le_sum fun i _ => card_filter_fst_eq_le ((filter_subset _ _).trans hG) i
      _ = Z.card * 2 ^ (n - 1) := by rw [sum_const, smul_eq_mul]
  have h1 : ((G \ affineSeed a b).filter fun e => e.1 ∈ nonconstDirs a) =
      addedIn a b (nonconstDirs a) G := rfl
  rw [h1] at hsplit
  have h2 := (card_le_card hconst).trans hZcard
  omega

end SquareFreeAffine

end MathProofs.Erdos86.Barriers

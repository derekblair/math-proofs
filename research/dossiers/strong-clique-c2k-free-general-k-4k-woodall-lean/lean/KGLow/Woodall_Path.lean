module

public import KGLow.Woodall_List

/-!
  #2a `KGLow.Woodall_Path`: Longest cycle/path list extractors and degree bounds for the
  endpoints of a longest exterior path (Steps 1 & 3 of Lemma W2, `PROOF_R1.md` §2.3).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

/-- List-based representation of a simple path of `≥ 1` vertices in `F`. -/
def IsPathList {W : Type*} (F : SimpleGraph W) (P : List W) : Prop :=
  1 ≤ P.length ∧ P.Nodup ∧ P.IsChain F.Adj

/-- Simple path of `≥ 1` vertices all lying inside `R`. -/
def IsPathListIn {W : Type*} (F : SimpleGraph W) (R : Finset W) (P : List W) : Prop :=
  IsPathList F P ∧ ∀ x ∈ P, x ∈ R

lemma isPathList_reverse {W : Type*} {F : SimpleGraph W} {P : List W}
    (hP : IsPathList F P) : IsPathList F P.reverse :=
  ⟨by simpa using hP.1, List.nodup_reverse.mpr hP.2.1, isChain_reverse_symm F hP.2.2⟩

lemma isPathListIn_reverse {W : Type*} {F : SimpleGraph W} {R : Finset W} {P : List W}
    (hP : IsPathListIn F R P) : IsPathListIn F R P.reverse :=
  ⟨isPathList_reverse hP.1, fun x hx => hP.2 x (List.mem_reverse.mp hx)⟩

/-- Extract a longest simple cycle list in a finite graph `F` that contains at least one cycle. -/
theorem exists_longest_cycleList {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hex : ∃ L : List W, IsCycleList F L) :
    ∃ C : List W, IsCycleList F C ∧ ∀ L : List W, IsCycleList F L → L.length ≤ C.length := by
  classical
  let P : ℕ → Prop := fun k => ∃ L : List W, IsCycleList F L ∧ L.length = k
  obtain ⟨L0, hL0⟩ := hex
  have hL0_le : L0.length ≤ Fintype.card W := by
    simpa [List.toFinset_card_of_nodup hL0.2.1] using Finset.card_le_univ L0.toFinset
  let c := Nat.findGreatest P (Fintype.card W)
  have hc_spec : P c := Nat.findGreatest_spec hL0_le ⟨L0, hL0, rfl⟩
  obtain ⟨C, hC, hC_len⟩ := hc_spec
  refine ⟨C, hC, fun L hL => ?_⟩
  have hL_le : L.length ≤ Fintype.card W := by
    simpa [List.toFinset_card_of_nodup hL.2.1] using Finset.card_le_univ L.toFinset
  have hle := Nat.le_findGreatest (P := P) hL_le ⟨L, hL, rfl⟩
  omega

/-- Extract a longest simple path list in `F` contained inside a nonempty `R : Finset W`. -/
theorem exists_longest_pathListIn {W : Type*} (F : SimpleGraph W) {R : Finset W}
    (hR : R.Nonempty) :
    ∃ P : List W, IsPathListIn F R P ∧ ∀ Q : List W, IsPathListIn F R Q → Q.length ≤ P.length := by
  classical
  let Qpred : ℕ → Prop := fun k => ∃ P : List W, IsPathListIn F R P ∧ P.length = k
  obtain ⟨x0, hx0⟩ := hR
  have h1 : IsPathListIn F R [x0] :=
    ⟨⟨by simp, List.nodup_singleton x0, List.IsChain.singleton x0⟩,
      fun y hy => by simp only [List.mem_singleton] at hy; exact hy ▸ hx0⟩
  have h1_le : ([x0] : List W).length ≤ R.card := by
    simp only [List.length_singleton]; exact Finset.card_pos.mpr ⟨x0, hx0⟩
  let p := Nat.findGreatest Qpred R.card
  have hp_spec : Qpred p := Nat.findGreatest_spec h1_le ⟨[x0], h1, rfl⟩
  obtain ⟨P, hP, hP_len⟩ := hp_spec
  refine ⟨P, hP, fun Q hQ => ?_⟩
  have hQ_sub : Q.toFinset ⊆ R := fun y hy => hQ.2 y (List.mem_toFinset.mp hy)
  have hQ_le : Q.length ≤ R.card := by
    simpa [List.toFinset_card_of_nodup hQ.1.2.1] using Finset.card_le_card hQ_sub
  have hle := Nat.le_findGreatest (P := Qpred) hQ_le ⟨Q, hQ, rfl⟩
  omega

/-- Partition `F.degree w` across `R = {x | x ∉ C}` and `C` when `w ∈ R`. -/
lemma degree_eq_nbrs_R_add_cycle {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (C : List W) (hC : IsCycleList F C) (w : W) :
    F.degree w = (F.neighborFinset w ∩ Finset.univ.filter (fun x => x ∉ C)).card +
      (Finset.univ.filter fun i : Fin C.length => F.Adj w (cycleVert C i)).card := by
  let R := Finset.univ.filter fun x : W => x ∉ C
  let A := Finset.univ.filter fun i : Fin C.length => F.Adj w (cycleVert C i)
  have hC_sub : A.image (cycleVert C) = F.neighborFinset w ∩ C.toFinset := by
    ext y
    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, F.mem_neighborFinset, List.mem_toFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, List.getElem_mem _⟩
    · rintro ⟨hyw, hyC⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hyC
      exact ⟨⟨idx, hidx⟩, hyw, rfl⟩
  have hA_card : A.card = (F.neighborFinset w ∩ C.toFinset).card := by
    rw [← hC_sub, Finset.card_image_of_injective _ (cycleVert_injective hC)]
  have hdisj : Disjoint (F.neighborFinset w ∩ R) (F.neighborFinset w ∩ C.toFinset) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy1).2).2
      (List.mem_toFinset.mp (Finset.mem_inter.mp hy2).2)
  have hunion : (F.neighborFinset w ∩ R) ∪ (F.neighborFinset w ∩ C.toFinset) =
      F.neighborFinset w := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_filter, Finset.mem_univ,
      true_and, List.mem_toFinset]
    by_cases hy : y ∈ C <;> simp [hy]
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, F.card_neighborFinset_eq_degree] at hcard
  change F.degree w = (F.neighborFinset w ∩ R).card + A.card
  omega

/-- Step 1 of Lemma W2: every `R`-neighbor of the head of a maximal `P` lies in `P \ {head}`. -/
lemma head_nbrs_in_R_subset {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] {R : Finset W} {P : List W}
    (hP : IsPathListIn F R P) (hmax : ∀ Q : List W, IsPathListIn F R Q → Q.length ≤ P.length)
    (hP_ne : P ≠ []) :
    F.neighborFinset (P.head hP_ne) ∩ R ⊆ P.toFinset.erase (P.head hP_ne) := by
  intro y hy
  obtain ⟨hy_nbr, hyR⟩ := Finset.mem_inter.mp hy
  have hadj : F.Adj (P.head hP_ne) y := (F.mem_neighborFinset _ _).mp hy_nbr
  have hy_ne : y ≠ P.head hP_ne := hadj.ne.symm
  refine Finset.mem_erase.mpr ⟨hy_ne, List.mem_toFinset.mpr ?_⟩
  by_contra hyP
  let Q := y :: P
  have hQ_len : Q.length = P.length + 1 := List.length_cons
  have hQ_nd : Q.Nodup := List.nodup_cons.mpr ⟨hyP, hP.1.2.1⟩
  have hQ_ch : Q.IsChain F.Adj := List.isChain_cons.mpr ⟨fun z hz => by
    rw [List.head?_eq_some_head hP_ne, Option.mem_some_iff] at hz
    exact hz ▸ hadj.symm, hP.1.2.2⟩
  have hQ_in : IsPathListIn F R Q := ⟨⟨by omega, hQ_nd, hQ_ch⟩, fun z hz => by
    simp only [Q, List.mem_cons] at hz
    rcases hz with rfl | hzP
    · exact hyR
    · exact hP.2 z hzP⟩
  have hle := hmax Q hQ_in
  omega

lemma head_nbrs_in_R_le {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] {R : Finset W} {P : List W}
    (hP : IsPathListIn F R P) (hmax : ∀ Q : List W, IsPathListIn F R Q → Q.length ≤ P.length)
    (hP_ne : P ≠ []) :
    (F.neighborFinset (P.head hP_ne) ∩ R).card ≤ P.length - 1 := by
  have hsub := head_nbrs_in_R_subset F hP hmax hP_ne
  have hmem : P.head hP_ne ∈ P.toFinset := List.mem_toFinset.mpr (List.head_mem hP_ne)
  calc (F.neighborFinset (P.head hP_ne) ∩ R).card
      ≤ (P.toFinset.erase (P.head hP_ne)).card := Finset.card_le_card hsub
    _ = P.toFinset.card - 1 := Finset.card_erase_of_mem hmem
    _ = P.length - 1 := by rw [List.toFinset_card_of_nodup hP.1.2.1]

/-- Step 3 of Lemma W2: `d_R(head P) + 1 ≤ c` for a longest cycle of length `c ≥ 3`. -/
lemma head_nbrs_in_R_add_one_le_cycle {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] {R : Finset W} {P C : List W}
    (hC : IsCycleList F C) (hmaxC : ∀ L : List W, IsCycleList F L → L.length ≤ C.length)
    (hP : IsPathListIn F R P) (hmaxP : ∀ Q : List W, IsPathListIn F R Q → Q.length ≤ P.length)
    (hP_ne : P ≠ []) :
    (F.neighborFinset (P.head hP_ne) ∩ R).card + 1 ≤ C.length := by
  let S := F.neighborFinset (P.head hP_ne) ∩ R
  change S.card + 1 ≤ C.length
  by_cases hS1 : S.card ≤ 1
  · have := hC.1; omega
  · have hsub := head_nbrs_in_R_subset F hP hmaxP hP_ne
    let T := Finset.univ.filter fun t : Fin P.length => 0 < t.1 ∧ F.Adj (P.head hP_ne) P[t.1]
    have hS_sub : S ⊆ T.image (fun t : Fin P.length => P[t.1]) := by
      intro y hy
      have hy_er := hsub hy
      have hy_ne : y ≠ P.head hP_ne := (Finset.mem_erase.mp hy_er).1
      have hyP : y ∈ P := List.mem_toFinset.mp (Finset.mem_erase.mp hy_er).2
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hyP
      have hidx_pos : 0 < idx := by
        by_contra h0
        have hiz : idx = 0 := by omega
        subst hiz
        exact hy_ne (List.head_eq_getElem hP_ne).symm
      have hadj : F.Adj (P.head hP_ne) P[idx] :=
        (F.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
      exact Finset.mem_image.mpr
        ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_pos, hadj⟩, rfl⟩
    have hS_le_T : S.card ≤ T.card :=
      (Finset.card_le_card hS_sub).trans Finset.card_image_le
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    let k₁ := T.max' hT_ne
    have hk₁_mem := Finset.max'_mem T hT_ne
    have hk₁_spec := (Finset.mem_filter.mp hk₁_mem).2
    have hT_rng : T.image Fin.val ⊆ (Finset.range (k₁.1 + 1)).erase 0 := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      have ht_pos : 0 < t.1 := (Finset.mem_filter.mp ht).2.1
      have ht_le : t ≤ k₁ := Finset.le_max' T t ht
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (Nat.lt_succ_of_le ht_le)⟩
    have hT_le_k₁ : T.card ≤ k₁.1 := by
      have hinj : Function.Injective (Fin.val : Fin P.length → ℕ) := Fin.val_injective
      calc T.card = (T.image Fin.val).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ ((Finset.range (k₁.1 + 1)).erase 0).card := Finset.card_le_card hT_rng
        _ = k₁.1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos _)),
            Finset.card_range]; omega
    have hk₁_ge2 : 2 ≤ k₁.1 := by omega
    let L := P.take (k₁.1 + 1)
    have hL_len : L.length = k₁.1 + 1 := by
      dsimp [L]; rw [List.length_take]; omega
    have hL_nd : L.Nodup := (List.take_sublist _ P).nodup hP.1.2.1
    have hL_ch : L.IsChain F.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have hi' : i + 1 < P.length := by omega
      have hch := List.isChain_iff_getElem.mp hP.1.2.2 i hi'
      simpa [L, List.getElem_take] using hch
    have hL_ne : L ≠ [] := by intro h; simp [h] at hL_len
    have hL_head : L.head hL_ne = P.head hP_ne := by
      rw [List.head_eq_getElem, List.head_eq_getElem]; simp [L]
    have hL_last : L.getLast hL_ne = P[k₁.1] := by
      rw [List.getLast_eq_getElem]; simp [L, hL_len]
    have hclose : F.Adj (L.getLast hL_ne) (L.head hL_ne) := by
      rw [hL_last, hL_head]
      exact hk₁_spec.2.symm
    have hC_ge := hmaxC L ⟨by omega, hL_nd, hL_ch, fun _ => hclose⟩
    omega

/-- Step 3b of Lemma W2: `2 ≤ |A|` for the head of a longest exterior path when `p ≥ 2`. -/
lemma head_nbrs_in_cycle_ge_two {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] {C P : List W}
    (hC : IsCycleList F C) (hmaxC : ∀ L : List W, IsCycleList F L → L.length ≤ C.length)
    (hC_lt : C.length < Fintype.card W)
    (hdeg_all : ∀ x : W, x ∉ C → Fintype.card W / 2 + 1 ≤ F.degree x)
    (hP : IsPathListIn F (Finset.univ.filter fun x => x ∉ C) P)
    (hmaxP : ∀ Q : List W, IsPathListIn F (Finset.univ.filter fun x => x ∉ C) Q → Q.length ≤ P.length)
    (hP_ne : P ≠ []) :
    2 ≤ (Finset.univ.filter fun i : Fin C.length => F.Adj (P.head hP_ne) (cycleVert C i)).card := by
  let R := Finset.univ.filter fun x : W => x ∉ C
  let w := P.head hP_ne
  have hwR : w ∈ R := hP.2 w (List.head_mem hP_ne)
  have hwc : w ∉ C := (Finset.mem_filter.mp hwR).2
  have hdeg_w := hdeg_all w hwc
  have hpart_deg := degree_eq_nbrs_R_add_cycle F C hC w
  have hdR_c := head_nbrs_in_R_add_one_le_cycle F hC hmaxC hP hmaxP hP_ne
  have hdR_R : (F.neighborFinset w ∩ R).card ≤ R.card - 1 := by
    have hsub : F.neighborFinset w ∩ R ⊆ R.erase w := by
      intro y hy
      obtain ⟨hy_nbr, hyR⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_erase.mpr ⟨((F.mem_neighborFinset w y).mp hy_nbr).ne.symm, hyR⟩
    calc (F.neighborFinset w ∩ R).card
        ≤ (R.erase w).card := Finset.card_le_card hsub
      _ = R.card - 1 := Finset.card_erase_of_mem hwR
  have hR_card : R.card + C.length = Fintype.card W := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
      (p := fun x => x ∈ C)
    have hC_fin : Finset.univ.filter (fun x : W => x ∈ C) = C.toFinset := by
      ext x; simp
    have hR_eq : Finset.univ.filter (fun x : W => ¬ x ∈ C) = R := rfl
    rw [hC_fin, hR_eq, List.toFinset_card_of_nodup hC.2.1, Finset.card_univ] at hpart
    omega
  dsimp only [w] at hpart_deg hdR_R hdeg_w
  change F.degree (P.head hP_ne) = (F.neighborFinset (P.head hP_ne) ∩ R).card +
    (Finset.univ.filter fun i : Fin C.length => F.Adj (P.head hP_ne) (cycleVert C i)).card at hpart_deg
  change (F.neighborFinset (P.head hP_ne) ∩ R).card + 1 ≤ C.length at hdR_c
  omega

end

end KGLow

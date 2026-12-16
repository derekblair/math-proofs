import MathProofs.StrongCliqueBound.KGLow.Woodall_Bondy
import MathProofs.StrongCliqueBound.KGLow.Woodall_Path
import MathProofs.StrongCliqueBound.KGLow.Woodall_Gaps

/-!
  #2b `KGLow.Woodall_ExtDeg`: Lemma W2 (`exists_deg_le_half_outside_longest_cycle`)
  and Corollary W3 (`pancyclic_le_cycle_of_edges_gt`) of `PROOF_R1.md` §§2.3–2.4.
-/

namespace KGLow

open SimpleGraph

section

private lemma insert_cycle_step_absurd {W : Type*} (F : SimpleGraph W)
    {C : List W} (hC : IsCycleList F C) (hmaxC : ∀ L : List W, IsCycleList F L → L.length ≤ C.length)
    {w : W} (hwC : w ∉ C) {x : Fin C.length}
    (hx : F.Adj w (cycleVert C x))
    (hs : F.Adj w (cycleVert C (succFin C.length (by have := hC.1; omega) x))) :
    False := by
  have hc_pos : 0 < C.length := by have := hC.1; omega
  let y := succFin C.length hc_pos x
  let slice := cycSlice hc_pos (cycleVert C) y.1 C.length
  have hslice_len : slice.length = C.length := cycSlice_length hc_pos (cycleVert C) _ _
  have hslice_ne : slice ≠ [] := by intro h; simp [h] at hslice_len; have := hC.1; omega
  let L := w :: slice
  have hL_len : L.length = C.length + 1 := by simp only [L, List.length_cons, hslice_len]
  have hL_nd : L.Nodup := List.nodup_cons.mpr ⟨fun hmem => by
    rw [mem_cycSlice] at hmem
    obtain ⟨t, _, ht⟩ := hmem
    exact hwC (ht ▸ List.getElem_mem _),
    cycSlice_nodup hc_pos (cycleVert C) (cycleVert_injective hC) _ _ le_rfl⟩
  have hL_ch : L.IsChain F.Adj := by
    refine List.isChain_cons.mpr ⟨?_, cycSlice_isChain hc_pos (cycleVert C) (cycleVert_adj_succ hC) _ _⟩
    intro b hb
    rw [List.head?_eq_some_head hslice_ne, Option.mem_some_iff] at hb
    have hh : slice.head hslice_ne = cycleVert C y := by
      have := cycSlice_head hc_pos (cycleVert C) y.1 (C.length - 1)
        (by simpa [show C.length - 1 + 1 = C.length by omega] using hslice_ne)
      simpa [slice, show C.length - 1 + 1 = C.length by omega, Nat.mod_eq_of_lt y.2] using this
    rw [← hb, hh]
    exact hs
  have hL_ne : L ≠ [] := List.cons_ne_nil w slice
  have hclose : F.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    have hgl : L.getLast hL_ne = slice.getLast hslice_ne := List.getLast_cons hslice_ne
    have hh : L.head hL_ne = w := rfl
    rw [hgl, hh]
    have hl : slice.getLast hslice_ne = cycleVert C x := by
      have := cycSlice_getLast hc_pos (cycleVert C) y.1 (C.length - 1)
        (by simpa [show C.length - 1 + 1 = C.length by omega] using hslice_ne)
      have hmod : (y.1 + (C.length - 1)) % C.length = x.1 := by
        dsimp [y, succFin]
        rw [Nat.mod_add_mod, show x.1 + 1 + (C.length - 1) = x.1 + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
      have htmp : slice.getLast hslice_ne =
          cycleVert C ⟨(y.1 + (C.length - 1)) % C.length, Nat.mod_lt _ hc_pos⟩ := by
        simpa [slice, show C.length - 1 + 1 = C.length by omega] using this
      exact htmp.trans (congrArg (cycleVert C) (Fin.ext hmod))
    rw [hl]
    exact hx.symm
  have hle := hmaxC L ⟨by have := hC.1; omega, hL_nd, hL_ch, fun _ => hclose⟩
  omega

private lemma cross_gap_lower {W : Type*} (F : SimpleGraph W)
    {R : Finset W} {C P : List W} (hC : IsCycleList F C)
    (hmaxC : ∀ L : List W, IsCycleList F L → L.length ≤ C.length)
    (hP : IsPathListIn F R P) (hP_disj : ∀ z ∈ P, z ∉ C) (hP_ne : P ≠ [])
    {x y : Fin C.length} (hxy : x ≠ y)
    (hx : F.Adj (P.head hP_ne) (cycleVert C x))
    (hy : F.Adj (P.getLast hP_ne) (cycleVert C y)) :
    P.length + 1 ≤ cycDist C.length x y := by
  let c := C.length
  have hc_pos : 0 < c := by have := hC.1; omega
  let g := cycDist c x y
  have hg_bounds : 1 ≤ g ∧ g ≤ c - 1 := by
    dsimp [g, cycDist]
    have hx_ne : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
    by_cases hlt : x.1 < y.1
    · rw [ite_eq_left hlt]; omega
    · rw [ite_eq_right hlt]; omega
  let arc := cycSlice hc_pos (cycleVert C) y.1 (c - g + 1)
  have harc_len : arc.length = c - g + 1 := cycSlice_length hc_pos (cycleVert C) _ _
  have harc_ne : arc ≠ [] := by intro h; simp [h] at harc_len
  let L := arc ++ P
  have hL_len : L.length = (c - g + 1) + P.length := by
    dsimp [L]; rw [List.length_append, harc_len]
  have hL_nd : L.Nodup := by
    refine List.nodup_append.mpr ⟨cycSlice_nodup hc_pos (cycleVert C) (cycleVert_injective hC) _ _
      (by omega), hP.1.2.1, fun a ha b hb hab => ?_⟩
    subst hab
    rw [mem_cycSlice] at ha
    obtain ⟨t, _, rfl⟩ := ha
    exact hP_disj _ hb (List.getElem_mem _)
  have harc_head : arc.head harc_ne = cycleVert C y := by
    have := cycSlice_head hc_pos (cycleVert C) y.1 (c - g) harc_ne
    have htmp : arc.head harc_ne = cycleVert C ⟨y.1 % c, Nat.mod_lt _ hc_pos⟩ := by
      simpa [arc] using this
    exact htmp.trans (congrArg (cycleVert C) (Fin.ext (Nat.mod_eq_of_lt y.2)))
  have harc_last : arc.getLast harc_ne = cycleVert C x := by
    have := cycSlice_getLast hc_pos (cycleVert C) y.1 (c - g) harc_ne
    have hmod : (y.1 + (c - g)) % c = x.1 := by
      dsimp [g, cycDist]
      by_cases hlt : x.1 < y.1
      · rw [ite_eq_left hlt, show y.1 + (c - (y.1 - x.1)) = x.1 + c by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
      · rw [ite_eq_right hlt, show y.1 + (c - (c + y.1 - x.1)) = x.1 by omega, Nat.mod_eq_of_lt x.2]
    exact this.trans (congrArg (cycleVert C) (Fin.ext hmod))
  have hL_ch : L.IsChain F.Adj := by
    refine (cycSlice_isChain hc_pos (cycleVert C) (cycleVert_adj_succ hC) _ _).append
      hP.1.2.2 ?_
    intro a ha b hb
    rw [List.getLast?_eq_some_getLast harc_ne, Option.mem_some_iff] at ha
    rw [List.head?_eq_some_head hP_ne, Option.mem_some_iff] at hb
    rw [← ha, ← hb, harc_last]
    exact hx.symm
  have hL_ne : L ≠ [] := List.append_ne_nil_of_left_ne_nil harc_ne P
  have hclose : F.Adj (L.getLast hL_ne) (L.head hL_ne) := by
    dsimp [L]
    rw [List.getLast_append_of_right_ne_nil _ _ hP_ne, List.head_append_of_ne_nil harc_ne,
      harc_head]
    exact hy
  have hle := hmaxC L ⟨by have := hP.1.1; omega, hL_nd, hL_ch, fun _ => hclose⟩
  rw [hL_len] at hle
  dsimp only [c, g] at hle hg_bounds
  omega

private lemma step2_p1_absurd {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] {C P : List W}
    (hC : IsCycleList F C) (hmaxC : ∀ L : List W, IsCycleList F L → L.length ≤ C.length)
    (hC_lt : C.length < Fintype.card W)
    (hdeg_all : ∀ x : W, x ∉ C → Fintype.card W / 2 + 1 ≤ F.degree x)
    (hP : IsPathListIn F (Finset.univ.filter fun x => x ∉ C) P)
    (hmaxP : ∀ Q : List W, IsPathListIn F (Finset.univ.filter fun x => x ∉ C) Q → Q.length ≤ P.length)
    (hP1 : P.length = 1) : False := by
  have hP_ne : P ≠ [] := by intro h; simp [h] at hP1
  let w₁ := P.head hP_ne
  have hw₁_C : w₁ ∉ C := (Finset.mem_filter.mp (hP.2 w₁ (List.head_mem hP_ne))).2
  have hdR : (F.neighborFinset w₁ ∩ Finset.univ.filter fun x => x ∉ C).card = 0 := by
    have hle := head_nbrs_in_R_le F hP hmaxP hP_ne
    dsimp [w₁]
    rw [hP1] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hdeg := degree_eq_nbrs_R_add_cycle F C hC w₁
  have hdw₁ := hdeg_all w₁ hw₁_C
  let c := C.length
  have hc_pos : 0 < c := by have := hC.1; omega
  let A := Finset.univ.filter fun i : Fin c => F.Adj w₁ (cycleVert C i)
  have hA_ge : Fintype.card W / 2 + 1 ≤ A.card := by
    change F.degree w₁ = (F.neighborFinset w₁ ∩ Finset.univ.filter fun x => x ∉ C).card + A.card at hdeg
    omega
  have hnot_disj : ¬ Disjoint A (A.image (succFin c hc_pos)) := by
    intro hdisj
    have hle := Finset.card_le_univ (A ∪ A.image (succFin c hc_pos))
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (succFin_injective c hc_pos), Fintype.card_fin] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨j, hjA, hj_img⟩ := hnot_disj
  obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hj_img
  exact insert_cycle_step_absurd F hC hmaxC hw₁_C (Finset.mem_filter.mp hiA).2
    (Finset.mem_filter.mp hjA).2

/-- **Lemma W2 (Exterior Low-Degree Lemma):**
    If `C` is a longest simple cycle in `F` and `|V(C)| < n`, then some vertex `x ∉ V(C)`
    satisfies `F.degree x ≤ n / 2`. -/
theorem exists_deg_le_half_outside_longest_cycle
    {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    {C : List W} (hC : IsCycleList F C)
    (hmaxC : ∀ L : List W, IsCycleList F L → L.length ≤ C.length)
    (hC_lt : C.length < Fintype.card W) :
    ∃ x : W, x ∉ C ∧ F.degree x ≤ Fintype.card W / 2 := by
  by_contra hno
  have hdeg_all : ∀ x : W, x ∉ C → Fintype.card W / 2 + 1 ≤ F.degree x := fun x hx => by
    by_contra hlt; exact hno ⟨x, hx, by omega⟩
  let R := Finset.univ.filter fun x : W => x ∉ C
  have hR_card : R.card + C.length = Fintype.card W := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
      (p := fun x => x ∈ C)
    have hC_fin : Finset.univ.filter (fun x : W => x ∈ C) = C.toFinset := by ext x; simp
    rw [hC_fin, List.toFinset_card_of_nodup hC.2.1, Finset.card_univ] at hpart
    change C.length + R.card = Fintype.card W at hpart
    omega
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨P, hP, hmaxP⟩ := exists_longest_pathListIn F hR_ne
  by_cases hP1 : P.length = 1
  · exact step2_p1_absurd F hC hmaxC hC_lt hdeg_all hP hmaxP hP1
  · have hP2 : 2 ≤ P.length := by have := hP.1.1; omega
    have hP_ne : P ≠ [] := by intro h; simp [h] at hP2
    have hPrev_ne : P.reverse ≠ [] := by simp [hP_ne]
    have hPrev : IsPathListIn F R P.reverse := isPathListIn_reverse hP
    have hmaxPrev : ∀ Q : List W, IsPathListIn F R Q → Q.length ≤ P.reverse.length := fun Q hQ => by
      rw [List.length_reverse]; exact hmaxP Q hQ
    let c := C.length
    have hc_pos : 0 < c := by have := hC.1; omega
    let w₁ := P.head hP_ne
    let wₚ := P.getLast hP_ne
    have hw₁_C : w₁ ∉ C := (Finset.mem_filter.mp (hP.2 w₁ (List.head_mem hP_ne))).2
    have hwₚ_C : wₚ ∉ C := (Finset.mem_filter.mp (hP.2 wₚ (List.getLast_mem hP_ne))).2
    let A := Finset.univ.filter fun i : Fin c => F.Adj w₁ (cycleVert C i)
    let B := Finset.univ.filter fun i : Fin c => F.Adj wₚ (cycleVert C i)
    have hA2 : 2 ≤ A.card := head_nbrs_in_cycle_ge_two F hC hmaxC hC_lt hdeg_all hP hmaxP hP_ne
    have hB2 : 2 ≤ B.card := by
      have hb := head_nbrs_in_cycle_ge_two F hC hmaxC hC_lt hdeg_all hPrev hmaxPrev hPrev_ne
      simpa [B, wₚ, List.head_reverse] using hb
    have hdR1 := head_nbrs_in_R_le F hP hmaxP hP_ne
    have hdRp := head_nbrs_in_R_le F hPrev hmaxPrev hPrev_ne
    have hdeg1 := degree_eq_nbrs_R_add_cycle F C hC w₁
    have hdegp := degree_eq_nbrs_R_add_cycle F C hC wₚ
    have hdw₁ := hdeg_all w₁ hw₁_C
    have hdwₚ := hdeg_all wₚ hwₚ_C
    have hP_le_R : P.length ≤ R.card := by
      have hsub : P.toFinset ⊆ R := fun z hz => hP.2 z (List.mem_toFinset.mp hz)
      simpa [List.toFinset_card_of_nodup hP.1.2.1] using Finset.card_le_card hsub
    have hAB_lb : c + 3 ≤ A.card + B.card + P.length := by
      have hw_rev : P.reverse.head hPrev_ne = wₚ := List.head_reverse hPrev_ne
      rw [hw_rev, List.length_reverse] at hdRp
      change (F.neighborFinset w₁ ∩ R).card ≤ P.length - 1 at hdR1
      change (F.neighborFinset wₚ ∩ R).card ≤ P.length - 1 at hdRp
      change F.degree w₁ = (F.neighborFinset w₁ ∩ R).card + A.card at hdeg1
      change F.degree wₚ = (F.neighborFinset wₚ ∩ R).card + B.card at hdegp
      omega
    have hP_disj : ∀ z ∈ P, z ∉ C := fun z hz => (Finset.mem_filter.mp (hP.2 z hz)).2
    have hPrev_disj : ∀ z ∈ P.reverse, z ∉ C := fun z hz => hP_disj z (List.mem_reverse.mp hz)
    have hcross_gap : ∀ {x y : Fin c}, x ≠ y →
        ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) → P.length + 1 ≤ cycDist c x y := by
      intro x y hxy hc
      rcases hc with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
      · exact cross_gap_lower F hC hmaxC hP hP_disj hP_ne hxy
          (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hyB).2
      · have h1 := cross_gap_lower F hC hmaxC hPrev hPrev_disj hPrev_ne hxy
          (by rw [List.head_reverse]; exact (Finset.mem_filter.mp hxB).2)
          (by rw [List.getLast_reverse]; exact (Finset.mem_filter.mp hyA).2)
        simpa using h1
    have hgap2 : ∀ {x y : Fin c}, x ≠ y → x ∈ A ∪ B → y ∈ A ∪ B → 2 ≤ cycDist c x y := by
      intro x y hxy hxAB hyAB
      by_contra hlt
      have h1 : cycDist c x y = 1 := by
        dsimp [cycDist] at hlt ⊢
        have hne : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
        by_cases h : x.1 < y.1 <;> [rw [ite_eq_left h] at hlt ⊢; rw [ite_eq_right h] at hlt ⊢] <;> omega
      have hsuc : y = succFin c hc_pos x := by
        apply Fin.ext; dsimp [succFin, cycDist] at h1 ⊢
        by_cases h : x.1 < y.1
        · rw [ite_eq_left h] at h1
          have hyx : y.1 = x.1 + 1 := by omega
          rw [← hyx, Nat.mod_eq_of_lt y.2]
        · rw [ite_eq_right h] at h1
          have hx0 : x.1 = c - 1 := by omega
          have hy0 : y.1 = 0 := by omega
          rw [hx0, hy0, show c - 1 + 1 = c by omega, Nat.mod_self]
      rcases Finset.mem_union.mp hxAB with hxA | hxB <;>
      rcases Finset.mem_union.mp hyAB with hyA | hyB
      · exact insert_cycle_step_absurd F hC hmaxC hw₁_C
          (Finset.mem_filter.mp hxA).2 (hsuc ▸ (Finset.mem_filter.mp hyA).2)
      · have := hcross_gap hxy (Or.inl ⟨hxA, hyB⟩); omega
      · have := hcross_gap hxy (Or.inr ⟨hxB, hyA⟩); omega
      · exact insert_cycle_step_absurd F hC hmaxC hwₚ_C
          (Finset.mem_filter.mp hxB).2 (hsuc ▸ (Finset.mem_filter.mp hyB).2)
    let L_S := (List.finRange c).filter (fun i => decide (i ∈ A ∪ B))
    have hL_nd : L_S.Nodup := (List.nodup_finRange c).filter _
    have hL_pw : L_S.Pairwise (· < ·) := (List.pairwise_lt_finRange c).filter _
    have hL_ch : L_S.IsChain (fun a b : Fin c => a.1 < b.1) :=
      (hL_pw.imp fun {a b} hab => hab).isChain
    have hL_mem : ∀ z : Fin c, z ∈ L_S ↔ z ∈ A ∪ B := by
      intro z; simp [L_S, List.mem_filter]
    have hL_len : L_S.length = (A ∪ B).card := by
      have htf : L_S.toFinset = A ∪ B := by ext z; simp [hL_mem]
      rw [← List.toFinset_card_of_nodup hL_nd, htf]
    have hL2 : 2 ≤ L_S.length := by
      have : A.card ≤ (A ∪ B).card := Finset.card_le_card Finset.subset_union_left
      omega
    have hsum_c : ((cycPairs L_S).map fun p => cycDist c p.1 p.2).sum = c :=
      sum_cycDist_cycPairs hL2 hL_ch
    let cross := (cycPairs L_S).filter
      (fun p => decide ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)))
    have hpart_sum : ∀ ps : List (Fin c × Fin c),
        (∀ p ∈ ps, p.1 ≠ p.2 ∧ p.1 ∈ A ∪ B ∧ p.2 ∈ A ∪ B) →
        (ps.filter (fun p => decide ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)))).length *
            (P.length + 1) +
          (ps.filter (fun p => !decide ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)))).length * 2 ≤
          (ps.map fun p => cycDist c p.1 p.2).sum := by
      intro ps hps
      induction ps with
      | nil => simp
      | cons p rest ih =>
        have hp := hps p List.mem_cons_self
        have ih' := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        have hg2 := hgap2 hp.1 hp.2.1 hp.2.2
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hcr : (p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)
        · have hcg := hcross_gap hp.1 hcr
          simp only [decide_eq_true hcr, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
            List.length_cons, Nat.add_mul, Nat.one_mul] at ih' ⊢
          omega
        · have hdt : decide ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)) = false :=
            decide_eq_false hcr
          simp only [hdt, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, Nat.add_mul, Nat.one_mul] at ih' ⊢
          omega
    have hps_prop : ∀ p ∈ cycPairs L_S, p.1 ≠ p.2 ∧ p.1 ∈ A ∪ B ∧ p.2 ∈ A ∪ B := fun p hp => by
      have hp1 : p.1 ∈ L_S := (cycPairs_map_fst hL2) ▸ List.mem_map_of_mem hp
      have hne_LS : L_S ≠ [] := by intro h; simp [h] at hL2
      have hp2 : p.2 ∈ L_S.tail ++ [L_S.head hne_LS] :=
        (cycPairs_map_snd hL2) ▸ List.mem_map_of_mem hp
      have hp2' : p.2 ∈ L_S := by
        rw [List.mem_append, List.mem_singleton] at hp2
        rcases hp2 with ht | heq
        · exact List.mem_of_mem_tail ht
        · rw [heq]; exact List.head_mem hne_LS
      exact ⟨cycPairs_ne_of_nodup hL2 hL_nd p hp, (hL_mem p.1).mp hp1, (hL_mem p.2).mp hp2'⟩
    have hlb_sum := hpart_sum (cycPairs L_S) hps_prop
    have hlen_split : cross.length +
        ((cycPairs L_S).filter (fun p => !decide ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)))).length =
        (cycPairs L_S).length := by
      have haux : ∀ {α : Type _} (l : List α) (f : α → Bool),
          (l.filter f).length + (l.filter fun x => !f x).length = l.length := by
        intro _ l f
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons]
          cases f a <;> simp <;> omega
      exact haux (cycPairs L_S) _
    have hG_len : (cycPairs L_S).length = L_S.length := by
      rw [← List.length_map Prod.fst, cycPairs_map_fst hL2]
    have hcnt := cycPairs_cross_count A B hL2 hL_nd hL_mem hA2 hB2
    have hAB_card := Finset.card_union_add_card_inter A B
    let q := (A ∩ B).card
    let s := (A ∪ B).card
    change cross.length * (P.length + 1) +
        ((cycPairs L_S).filter (fun p => !decide ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)))).length * 2 ≤
        ((cycPairs L_S).map fun p => cycDist c p.1 p.2).sum at hlb_sum
    rw [hsum_c] at hlb_sum
    have hnon_eq : ((cycPairs L_S).filter
        (fun p => !decide ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A)))).length =
        s - cross.length := by omega
    rw [hnon_eq] at hlb_sum
    have hcr_le : cross.length ≤ s := by omega
    have hmono : ∀ k, k ≤ cross.length →
        k * (P.length + 1) + (s - k) * 2 ≤
          cross.length * (P.length + 1) + (s - cross.length) * 2 := fun k hk => by
      have hmul : (cross.length - k) * 2 ≤ (cross.length - k) * (P.length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.sub_mul, Nat.sub_mul] at hmul
      have hkc : k * 2 ≤ cross.length * 2 := Nat.mul_le_mul_right 2 hk
      have hkp : k * (P.length + 1) ≤ cross.length * (P.length + 1) := Nat.mul_le_mul_right _ hk
      omega
    by_cases hq1 : q ≤ 1
    · have h2 : 2 ≤ cross.length := by
        rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
        · exact hcnt.1 hq0
        · exact hcnt.2.1 (by omega)
      have hm1 := hmono 2 h2
      have hs2 : A.card ≤ s := Finset.card_le_card Finset.subset_union_left
      have hexp : 2 * (P.length + 1) + (s - 2) * 2 = 2 * P.length + 2 * s - 2 := by
        rw [Nat.mul_add, Nat.sub_mul]; omega
      omega
    · have hq2 : 2 ≤ q := by omega
      have hm1 := hmono q (hcnt.2.2 hq2)
      let q' := q - 1
      let p' := P.length - 1
      have hqp2 : 1 ≤ q' * p' := Nat.mul_le_mul (by omega : 1 ≤ q') (by omega : 1 ≤ p')
      have hq_le_s : q ≤ s := by
        change (A ∩ B).card ≤ (A ∪ B).card
        exact Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left)
      have hq_eq : q = q' + 1 := by omega
      have hp_eq : P.length = p' + 1 := by omega
      have hmul1 : q * (P.length + 1) = q' * p' + 2 * q' + p' + 2 := by
        rw [hq_eq, hp_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have hexp : q * (P.length + 1) + (s - q) * 2 =
          q' * p' + (s - q) + (2 * q + (s - q) + P.length - 1) := by
        rw [hmul1]; omega
      omega

end

end KGLow

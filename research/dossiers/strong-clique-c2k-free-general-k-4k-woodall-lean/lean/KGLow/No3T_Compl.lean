module

public import KGen.UnifiedAccounting

/-!
  #7a `KGLow.No3T_Compl`: Core `NO-3T` definitions (`extGNbrs`, `degInU`, `complDeg`,
  `slackE`, `scoreF`, `completeEdges`, `complEdges`), Lemma 5.2(1), and complement-split
  handshaking identities (`PROOF_R1.md` §5.2).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

lemma sum_card_filter_mem {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (S : Finset V) :
    ∑ e ∈ E, (S.filter (fun x => x ∈ e)).card =
      ∑ x ∈ S, (E.filter (fun e => x ∈ e)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- External `G`-neighbors of `x` outside `U` (`S_x^{ext}`). -/
def extGNbrs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) : Finset V :=
  Finset.univ.filter (fun w => w ∉ U ∧ G.Adj x w)

/-- Internal `G`-degree of `x` inside `U` (`d_x`). -/
def degInU {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) : ℕ :=
  (G.neighborFinset x ∩ U).card

/-- Complement degree of `x` inside `U` (`d̄_x`). -/
def complDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) : ℕ :=
  ((U.erase x).filter (fun y => ¬ G.Adj x y)).card

/-- Per-vertex slack `e_x = (Δ - deg_G(x)) + |S_x^{ext} \ N_x^{ext}|`. -/
def slackE {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V))
    (U : Finset V) (Δ : ℕ) (x : V) : ℕ :=
  (Δ - G.degree x) + (extGNbrs G U x \ KGen.extNbrs C U x).card

/-- Staircase score `f(x) = d_x + e_x`. -/
def scoreF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V))
    (U : Finset V) (Δ : ℕ) (x : V) : ℕ :=
  degInU G U x + slackE G C U Δ x

/-- All unordered distinct pairs inside `S`. -/
def completeEdges {V : Type*} [DecidableEq V] (S : Finset V) : Finset (Sym2 V) :=
  S.offDiag.image (fun p => s(p.1, p.2))

/-- Complement edges `E(F[S]) = \overline{G[S]}` as `Sym2 V` pairs inside `S`. -/
def complEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  completeEdges S \ KGen.inducedEdges G S

lemma extNbrs_subset_extGNbrs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V) (x : V) :
    KGen.extNbrs C U x ⊆ extGNbrs G U x := by
  intro w hw
  simp only [KGen.extNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw.1, hC _ hw.2⟩

/-- **Lemma 5.2(1):** Exact external-degree identity `|N_x^{ext}| + f(x) = Δ`. -/
theorem card_extNbrs_add_scoreF_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (Δ : ℕ) {x : V} (hx : G.degree x ≤ Δ) :
    (KGen.extNbrs C U x).card + scoreF G C U Δ x = Δ := by
  have hsub := extNbrs_subset_extGNbrs G C hC U x
  have hsdiff : (extGNbrs G U x \ KGen.extNbrs C U x).card + (KGen.extNbrs C U x).card =
      (extGNbrs G U x).card := Finset.card_sdiff_add_card_eq_card hsub
  have hext_eq : extGNbrs G U x = G.neighborFinset x \ U := by
    ext w
    simp [extGNbrs, Finset.mem_sdiff, G.mem_neighborFinset, and_comm]
  have hpart : (G.neighborFinset x ∩ U).card + (G.neighborFinset x \ U).card =
      (G.neighborFinset x).card := Finset.card_inter_add_card_sdiff (G.neighborFinset x) U
  rw [G.card_neighborFinset_eq_degree, ← hext_eq] at hpart
  unfold scoreF degInU slackE
  omega

lemma mem_completeEdges {V : Type*} [DecidableEq V] {S : Finset V} {e : Sym2 V} :
    e ∈ completeEdges S ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [completeEdges, Finset.mem_image, Finset.mem_offDiag, Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hxS, hyS, hxy⟩, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hxy, fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
      · exact ⟨hxy.symm, fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
    · rintro ⟨hab, hall⟩
      exact ⟨(a, b), ⟨hall a (Sym2.mem_mk_left a b), hall b (Sym2.mem_mk_right a b), hab⟩, rfl⟩

lemma complEdges_subset_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S' S : Finset V} (h : S' ⊆ S) :
    complEdges G S' ⊆ complEdges G S := by
  intro e he
  obtain ⟨hcomp, hnot⟩ := Finset.mem_sdiff.mp he
  rw [mem_completeEdges] at hcomp
  refine Finset.mem_sdiff.mpr ⟨mem_completeEdges.mpr ⟨hcomp.1, fun v hv => h (hcomp.2 v hv)⟩, ?_⟩
  intro hG
  exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hG).1, hcomp.2⟩)

private lemma inducedEdges_subset_completeEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    KGen.inducedEdges G S ⊆ completeEdges S := by
  intro e he
  obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
  rw [mem_completeEdges]
  refine ⟨?_, hall⟩
  rcases e with ⟨a, b⟩
  simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj (G.mem_edgeFinset.mp heG)

private lemma two_mul_card_of_subset_completeEdges {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (S : Finset V) (hE : E ⊆ completeEdges S) :
    2 * E.card = ∑ x ∈ S, (E.filter (fun e => x ∈ e)).card := by
  rw [← sum_card_filter_mem]
  calc 2 * E.card = ∑ _e ∈ E, 2 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ E, (S.filter (fun x => x ∈ e)).card := by
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨hnd, hall⟩ := mem_completeEdges.mp (hE he)
      rcases e with ⟨a, b⟩
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      have haS : a ∈ S := hall a (Sym2.mem_mk_left a b)
      have hbS : b ∈ S := hall b (Sym2.mem_mk_right a b)
      have hset : S.filter (fun x => x ∈ s(a, b)) = {a, b} := by
        ext x
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (rfl | rfl)
          · exact ⟨haS, Or.inl rfl⟩
          · exact ⟨hbS, Or.inr rfl⟩
      rw [hset, Finset.card_pair hab]

private lemma card_filter_inducedEdges_pt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {x : V} (hx : x ∈ U) :
    ((KGen.inducedEdges G U).filter (fun e => x ∈ e)).card = degInU G U x := by
  unfold degInU
  symm
  refine Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hyN, hyU⟩ := Finset.mem_inter.mp hy
    have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hyN
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, ?_⟩, ?_⟩
    · intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hx
      · exact hyU
    · exact Sym2.mem_mk_left x y
  · intro y₁ _ y₂ hy₂ heq
    have hne₂ : y₂ ≠ x := (G.ne_of_adj ((G.mem_neighborFinset x y₂).mp (Finset.mem_inter.mp hy₂).1)).symm
    rcases Sym2.eq_iff.mp heq with ⟨_, hy⟩ | ⟨hxy, _⟩
    · exact hy
    · exact absurd hxy.symm hne₂
  · intro e he
    obtain ⟨heIn, hxe⟩ := Finset.mem_filter.mp he
    obtain ⟨heG, hall⟩ := Finset.mem_filter.mp heIn
    rcases e with ⟨a, b⟩
    have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact ⟨b, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x b).mpr hadj, hall b (Sym2.mem_mk_right _ _)⟩, rfl⟩
    · exact ⟨a, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x a).mpr hadj.symm, hall a (Sym2.mem_mk_left _ _)⟩,
        Sym2.eq_swap⟩

lemma card_filter_complEdges_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V} (hx : x ∈ S) :
    ((complEdges G S).filter (fun e => x ∈ e)).card = complDeg G S x := by
  unfold complDeg
  symm
  refine Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hyEr, hnadj⟩ := Finset.mem_filter.mp hy
    obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hyEr
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_completeEdges.mpr ⟨?_, ?_⟩, ?_⟩,
      Sym2.mem_mk_left x y⟩
    · simp [Sym2.mk_isDiag_iff, hyx.symm]
    · intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
    · intro hIn
      exact hnadj ((G.mem_edgeFinset).mp (Finset.mem_filter.mp hIn).1)
  · intro y₁ _ y₂ hy₂ heq
    have hne₂ : y₂ ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₂).1).1
    rcases Sym2.eq_iff.mp heq with ⟨_, hy⟩ | ⟨hxy, _⟩
    · exact hy
    · exact absurd hxy.symm hne₂
  · intro e he
    obtain ⟨heF, hxe⟩ := Finset.mem_filter.mp he
    obtain ⟨hcomp, hnot⟩ := Finset.mem_sdiff.mp heF
    obtain ⟨hnd, hall⟩ := mem_completeEdges.mp hcomp
    rcases e with ⟨a, b⟩
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hnadj : ¬ G.Adj a b := fun hadj =>
      hnot (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, hall⟩)
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab.symm, hall b (Sym2.mem_mk_right _ _)⟩,
        hnadj⟩, rfl⟩
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, hall a (Sym2.mem_mk_left _ _)⟩,
        fun h => hnadj h.symm⟩, Sym2.eq_swap⟩

lemma degInU_add_complDeg_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {x : V} (hx : x ∈ U) :
    degInU G U x + complDeg G U x = U.card - 1 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := U.erase x) (p := fun y => G.Adj x y)
  have heq1 : (U.erase x).filter (fun y => G.Adj x y) = G.neighborFinset x ∩ U := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, G.mem_neighborFinset]
    exact ⟨fun ⟨⟨_, hyU⟩, hadj⟩ => ⟨hadj, hyU⟩,
      fun ⟨hadj, hyU⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hyU⟩, hadj⟩⟩
  rw [heq1] at hpart
  change degInU G U x + complDeg G U x = (U.erase x).card at hpart
  rw [Finset.card_erase_of_mem hx] at hpart
  exact hpart

lemma two_mul_inducedEdges_eq_sum_degInU {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    2 * (KGen.inducedEdges G U).card = ∑ x ∈ U, degInU G U x := by
  rw [two_mul_card_of_subset_completeEdges _ U (inducedEdges_subset_completeEdges G U)]
  exact Finset.sum_congr rfl fun x hx => card_filter_inducedEdges_pt G U hx

lemma two_mul_complEdges_eq_sum_complDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (complEdges G S).card = ∑ x ∈ S, complDeg G S x := by
  have hsub : complEdges G S ⊆ completeEdges S := Finset.sdiff_subset
  rw [two_mul_card_of_subset_completeEdges _ S hsub]
  exact Finset.sum_congr rfl fun x hx => card_filter_complEdges_eq G S hx

lemma two_mul_inducedEdges_add_complEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    2 * (KGen.inducedEdges G U).card + 2 * (complEdges G U).card = U.card * (U.card - 1) := by
  rw [two_mul_inducedEdges_eq_sum_degInU, two_mul_complEdges_eq_sum_complDeg,
    ← Finset.sum_add_distrib]
  calc ∑ x ∈ U, (degInU G U x + complDeg G U x)
      = ∑ _x ∈ U, (U.card - 1) := Finset.sum_congr rfl fun x hx => degInU_add_complDeg_eq G U hx
    _ = U.card * (U.card - 1) := by simp

lemma two_mul_complEdges_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U S B : Finset V}
    (hdisj : Disjoint S B) (hun : S ∪ B = U) :
    2 * (complEdges G U).card + 2 * (complEdges G B).card =
      2 * (complEdges G S).card + 2 * ∑ x ∈ B, complDeg G U x := by
  classical
  let F := complEdges G U
  let F_S := complEdges G S
  let F_B := complEdges G B
  have hFS_sub : F_S ⊆ F := complEdges_subset_of_subset G (hun ▸ Finset.subset_union_left)
  have hFB_sub : F_B ⊆ F := complEdges_subset_of_subset G (hun ▸ Finset.subset_union_right)
  have hpt : ∀ e ∈ F,
      2 + (if e ∈ F_B then 2 else 0) =
        (if e ∈ F_S then 2 else 0) + 2 * (B.filter (fun x => x ∈ e)).card := by
    intro e he
    obtain ⟨hcomp, hnot⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hnd, hall⟩ := mem_completeEdges.mp hcomp
    rcases e with ⟨a, b⟩
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hnotG : s(a, b) ∉ G.edgeFinset := fun hG => hnot (Finset.mem_filter.mpr ⟨hG, hall⟩)
    have mem_F_sub : ∀ T : Finset V, s(a, b) ∈ complEdges G T ↔ a ∈ T ∧ b ∈ T := fun T => by
      constructor
      · intro hT
        have hT' := mem_completeEdges.mp (Finset.mem_sdiff.mp hT).1
        exact ⟨hT'.2 a (Sym2.mem_mk_left a b), hT'.2 b (Sym2.mem_mk_right a b)⟩
      · rintro ⟨haT, hbT⟩
        refine Finset.mem_sdiff.mpr ⟨mem_completeEdges.mpr ⟨hnd, fun v hv => ?_⟩,
          fun hIn => hnotG (Finset.mem_filter.mp hIn).1⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
    have haU : a ∈ S ∪ B := hun ▸ hall a (Sym2.mem_mk_left a b)
    have hbU : b ∈ S ∪ B := hun ▸ hall b (Sym2.mem_mk_right a b)
    have hBS : ∀ z, z ∈ B → z ∈ S → False := fun z hzB hzS => Finset.disjoint_left.mp hdisj hzS hzB
    rcases Finset.mem_union.mp haU with haS | haB <;> rcases Finset.mem_union.mp hbU with hbS | hbB
    · have hFB' : s(a, b) ∉ F_B := fun h => hBS a ((mem_F_sub B).mp h).1 haS
      have hFS' : s(a, b) ∈ F_S := (mem_F_sub S).mpr ⟨haS, hbS⟩
      have hfil : B.filter (fun x => x ∈ s(a, b)) = ∅ := by
        ext x; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.notMem_empty, iff_false]
        rintro ⟨hxB, rfl | rfl⟩
        · exact hBS _ hxB haS
        · exact hBS _ hxB hbS
      rw [hfil]; simp [hFB', hFS']
    · have hFB' : s(a, b) ∉ F_B := fun h => hBS a ((mem_F_sub B).mp h).1 haS
      have hFS' : s(a, b) ∉ F_S := fun h => hBS b hbB ((mem_F_sub S).mp h).2
      have hfil : B.filter (fun x => x ∈ s(a, b)) = {b} := by
        ext x; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hxB, rfl | rfl⟩
          · exact absurd hxB (fun h => hBS _ h haS)
          · rfl
        · rintro rfl; exact ⟨hbB, Or.inr rfl⟩
      rw [hfil]; simp [hFB', hFS']
    · have hFB' : s(a, b) ∉ F_B := fun h => hBS b ((mem_F_sub B).mp h).2 hbS
      have hFS' : s(a, b) ∉ F_S := fun h => hBS a haB ((mem_F_sub S).mp h).1
      have hfil : B.filter (fun x => x ∈ s(a, b)) = {a} := by
        ext x; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hxB, rfl | rfl⟩
          · rfl
          · exact absurd hxB (fun h => hBS _ h hbS)
        · rintro rfl; exact ⟨haB, Or.inl rfl⟩
      rw [hfil]; simp [hFB', hFS']
    · have hFB' : s(a, b) ∈ F_B := (mem_F_sub B).mpr ⟨haB, hbB⟩
      have hFS' : s(a, b) ∉ F_S := fun h => hBS a haB ((mem_F_sub S).mp h).1
      have hfil : B.filter (fun x => x ∈ s(a, b)) = {a, b} := by
        ext x; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (rfl | rfl) <;> [exact ⟨haB, Or.inl rfl⟩; exact ⟨hbB, Or.inr rfl⟩]
      rw [hfil, Finset.card_pair hab]; simp [hFB', hFS']
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsumB : ∑ e ∈ F, (if e ∈ F_B then 2 else 0) = 2 * F_B.card := by
    rw [← Finset.sum_filter (s := F) (p := fun e => e ∈ F_B),
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hFB_sub]
    simp [Nat.mul_comm]
  have hsumS : ∑ e ∈ F, (if e ∈ F_S then 2 else 0) = 2 * F_S.card := by
    rw [← Finset.sum_filter (s := F) (p := fun e => e ∈ F_S),
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hFS_sub]
    simp [Nat.mul_comm]
  have hsumDeg : ∑ e ∈ F, 2 * (B.filter (fun x => x ∈ e)).card = 2 * ∑ x ∈ B, complDeg G U x := by
    rw [← Finset.mul_sum, sum_card_filter_mem]
    congr 1
    exact Finset.sum_congr rfl fun x hx =>
      card_filter_complEdges_eq G U (hun ▸ Finset.subset_union_right hx)
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm F.card 2, hsumB, hsumS, hsumDeg] at hsum
  exact hsum

end
end KGLow

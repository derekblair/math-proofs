/-
  Erdős Problem #149 — Soundness of the SAT Encoding & Final Conditional Theorem (M3)

  Combines M1 (`Reduction.lean`) and M2 (`CNF.lean`):
  1. Proves `exists_perm_antitone` and lifts block permutations on `S = [2, r₀)` and
     `O = [r₀, n)` to obtain a `SortedWitness Δ T` satisfying both SB1 and SB2 while
     preserving all `ReducedWitness` invariants.
  2. Proves that `baseAssign` satisfies `coreClauses n r₀` and satisfies all degree,
     clique-size, and SB2 lexicographic bounds, then extends `baseAssign` via
     `chainBlocks_sound` to a global `σ : ℕ → Bool` with `evalCNF σ (cnfGen n r₀ Δ T).1 = true`.
  3. Specializes to `Δ = 5, T = 30`:
     - `strong_clique_5_30_implies_cases5_sat`:
         `MaxDegreeLe G 5 → IsStrongClique G C 30 → ∃ p ∈ cases5, ∃ σ, evalCNF σ (cnf p.1 p.2) = true`
     - `strong_clique_bound_deg5_conditional`:
         assuming external UNSAT of the 78 CNFs in `cases5` as an explicit hypothesis
         (no axioms, no `native_decide`, no `sorry`), every strong clique has `C.card ≤ 29`.
  4. Proves `cnf_valid`: every literal in `cnf n r₀` has `1 ≤ l.natAbs ≤ cnfNumVars n r₀`,
     certifying DIMACS header validity for M4.
-/

import Reduction
import CNF

open scoped Classical
open SimpleGraph Finset

namespace Erdos149

/-! ### Part 1: Antitone Permutation Sorting & Block Permutation Lifting -/

/-- Any function `f : Fin m → ℕ` can be permuted into antitone (non-increasing) order. -/
lemma exists_perm_antitone : ∀ {m : ℕ} (f : Fin m → ℕ),
    ∃ π : Equiv.Perm (Fin m), ∀ i j : Fin m, i ≤ j → f (π j) ≤ f (π i)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | m + 1, f => by
    obtain ⟨k, _, hk_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1))) f Finset.univ_nonempty
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 k
    let f' : Fin m → ℕ := fun i => f (τ i.succ)
    obtain ⟨π', hπ'⟩ := exists_perm_antitone f'
    let ρ : Equiv.Perm (Fin (m + 1)) :=
      { toFun := Fin.cases 0 (fun i => (π' i).succ)
        invFun := Fin.cases 0 (fun i => (π'.symm i).succ)
        left_inv := by
          intro x
          refine Fin.cases ?_ ?_ x
          · simp
          · intro i; simp
        right_inv := by
          intro x
          refine Fin.cases ?_ ?_ x
          · simp
          · intro i; simp }
    refine ⟨ρ.trans τ, ?_⟩
    intro i j
    refine Fin.cases ?_ ?_ i
    · intro _
      have h0 : (ρ.trans τ) 0 = k := by
        simp [ρ, τ, Equiv.trans_apply]
      rw [h0]
      exact hk_max ((ρ.trans τ) j) (Finset.mem_univ _)
    · intro i'
      refine Fin.cases ?_ ?_ j
      · intro hle
        exact absurd hle (by simp)
      · intro j' hle
        have hle' : i' ≤ j' := by
          simp only [Fin.le_def, Fin.val_succ] at hle ⊢
          omega
        simpa [ρ, f', Equiv.trans_apply] using hπ' i' j' hle'

/-- Lift a permutation `π` of `Fin (b - a)` to a permutation of `Fin n` acting on `[a, b)`
    and fixing all indices outside `[a, b)`. -/
def liftBlockPerm (a b n : ℕ) (hab : a ≤ b) (hbn : b ≤ n) (π : Equiv.Perm (Fin (b - a))) :
    Equiv.Perm (Fin n) where
  toFun x :=
    if h : a ≤ x.1 ∧ x.1 < b then
      ⟨a + (π ⟨x.1 - a, by omega⟩).1, by have := (π ⟨x.1 - a, by omega⟩).2; omega⟩
    else x
  invFun x :=
    if h : a ≤ x.1 ∧ x.1 < b then
      ⟨a + (π.symm ⟨x.1 - a, by omega⟩).1, by have := (π.symm ⟨x.1 - a, by omega⟩).2; omega⟩
    else x
  left_inv x := by
    by_cases h : a ≤ x.1 ∧ x.1 < b
    · have hπ_lt := (π ⟨x.1 - a, by omega⟩).2
      have h2 : a ≤ a + (π ⟨x.1 - a, by omega⟩).1 ∧ a + (π ⟨x.1 - a, by omega⟩).1 < b := by omega
      simp only [dif_pos h, dif_pos h2]
      apply Fin.ext
      dsimp only
      have hsub : (⟨a + (π ⟨x.1 - a, by omega⟩).1 - a, by omega⟩ : Fin (b - a)) =
          π ⟨x.1 - a, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have hval : (π.symm ⟨a + (π ⟨x.1 - a, by omega⟩).1 - a, by omega⟩).1 = x.1 - a := by
        rw [hsub, Equiv.symm_apply_apply]
      omega
    · simp [dif_neg h]
  right_inv x := by
    by_cases h : a ≤ x.1 ∧ x.1 < b
    · have hπ_lt := (π.symm ⟨x.1 - a, by omega⟩).2
      have h2 : a ≤ a + (π.symm ⟨x.1 - a, by omega⟩).1 ∧
          a + (π.symm ⟨x.1 - a, by omega⟩).1 < b := by omega
      simp only [dif_pos h, dif_pos h2]
      apply Fin.ext
      dsimp only
      have hsub : (⟨a + (π.symm ⟨x.1 - a, by omega⟩).1 - a, by omega⟩ : Fin (b - a)) =
          π.symm ⟨x.1 - a, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have hval : (π ⟨a + (π.symm ⟨x.1 - a, by omega⟩).1 - a, by omega⟩).1 = x.1 - a := by
        rw [hsub, Equiv.apply_symm_apply]
      omega
    · simp [dif_neg h]

lemma liftBlockPerm_apply_of_lt {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (π : Equiv.Perm (Fin (b - a))) {x : Fin n} (hx : x.1 < a) :
    liftBlockPerm a b n hab hbn π x = x := by
  unfold liftBlockPerm
  dsimp only [Equiv.coe_fn_mk]
  rw [dif_neg (by omega)]

lemma liftBlockPerm_apply_of_ge {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (π : Equiv.Perm (Fin (b - a))) {x : Fin n} (hx : b ≤ x.1) :
    liftBlockPerm a b n hab hbn π x = x := by
  unfold liftBlockPerm
  dsimp only [Equiv.coe_fn_mk]
  rw [dif_neg (by omega)]

lemma liftBlockPerm_apply_in {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (π : Equiv.Perm (Fin (b - a))) (i : Fin (b - a)) :
    liftBlockPerm a b n hab hbn π ⟨a + i.1, by omega⟩ =
      ⟨a + (π i).1, by have := (π i).2; omega⟩ := by
  unfold liftBlockPerm
  dsimp only [Equiv.coe_fn_mk]
  rw [dif_pos (by omega)]
  apply Fin.ext
  dsimp only
  have hi : (⟨a + i.1 - a, by omega⟩ : Fin (b - a)) = i := by
    apply Fin.ext; dsimp; omega
  have hval : (π ⟨a + i.1 - a, by omega⟩).1 = (π i).1 := congrArg Fin.val (congrArg π hi)
  omega

lemma liftBlockPerm_in_iff {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (π : Equiv.Perm (Fin (b - a))) (x : Fin n) :
    (a ≤ (liftBlockPerm a b n hab hbn π x).1 ∧ (liftBlockPerm a b n hab hbn π x).1 < b) ↔
      (a ≤ x.1 ∧ x.1 < b) := by
  unfold liftBlockPerm
  dsimp only [Equiv.coe_fn_mk]
  split_ifs with h
  · have := (π ⟨x.1 - a, by omega⟩).2
    dsimp only
    constructor <;> intro _ <;> omega
  · rfl

lemma liftBlockPerm_lt_a_iff {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (π : Equiv.Perm (Fin (b - a))) (x : Fin n) :
    (liftBlockPerm a b n hab hbn π x).1 < a ↔ x.1 < a := by
  unfold liftBlockPerm
  dsimp only [Equiv.coe_fn_mk]
  split_ifs with h
  · dsimp only
    constructor <;> intro hlt <;> omega
  · rfl

lemma liftBlockPerm_ge_b_iff {a b n : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    (π : Equiv.Perm (Fin (b - a))) (x : Fin n) :
    b ≤ (liftBlockPerm a b n hab hbn π x).1 ↔ b ≤ x.1 := by
  unfold liftBlockPerm
  dsimp only [Equiv.coe_fn_mk]
  split_ifs with h
  · have := (π ⟨x.1 - a, by omega⟩).2
    dsimp only
    constructor <;> intro hge <;> omega
  · rfl

/-! ### Binary Value Equivalence for `lexGeBool` -/

/-- Big-endian unsigned binary value of a boolean list (`true = 1`, `false = 0`). -/
def boolListVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + boolListVal bs

lemma boolListVal_lt : ∀ (xs : List Bool), boolListVal xs < 2 ^ xs.length
  | [] => by simp [boolListVal]
  | b :: bs => by
    have ih := boolListVal_lt bs
    simp only [boolListVal, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

lemma boolListVal_le_iff_lexGeBool :
    ∀ {xs ys : List Bool}, xs.length = ys.length →
      (boolListVal ys ≤ boolListVal xs ↔ lexGeBool xs ys)
  | [], [], _ => by simp [boolListVal, lexGeBool]
  | a :: as, b :: bs, hlen => by
    have hlen' : as.length = bs.length := by simpa using hlen
    have ih := boolListVal_le_iff_lexGeBool hlen'
    have ha := boolListVal_lt as
    have hb := boolListVal_lt bs
    rw [hlen'] at ha
    simp only [boolListVal, lexGeBool, hlen']
    cases a <;> cases b <;> simp <;> omega

/-! ### Transporting a `ReducedWitness` Along a Layout-Preserving Permutation -/

/-- Transport a `ReducedWitness` along a permutation `e : Equiv.Perm (Fin w.n')` that fixes `0, 1`
    and preserves `< r₀` (so `G₁ := G'.comap e`, `C₁ := C'.image (Sym2.map e.symm)`). -/
noncomputable def transportWitness {Δ T : ℕ} (w : ReducedWitness Δ T)
    (e : Equiv.Perm (Fin w.n'))
    (h0 : e ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ =
            ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩)
    (h1 : e ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ =
            ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩)
    (hR : ∀ v : Fin w.n', (e v).1 < w.r₀ ↔ v.1 < w.r₀) :
    ReducedWitness Δ T := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let G₁ : SimpleGraph (Fin w.n') := w.G'.comap e
  let C₁ : Finset (Sym2 (Fin w.n')) := w.C'.image (Sym2.map e.symm)
  have h0_symm : e.symm ⟨0, h0_lt⟩ = ⟨0, h0_lt⟩ := by
    apply e.injective; simp [h0]
  have h1_symm : e.symm ⟨1, h1_lt⟩ = ⟨1, h1_lt⟩ := by
    apply e.injective; simp [h1]
  have hR_symm : ∀ v : Fin w.n', (e.symm v).1 < w.r₀ ↔ v.1 < w.r₀ := by
    intro v
    have := hR (e.symm v)
    simpa using this.symm
  have hge2 : ∀ v : Fin w.n', 2 ≤ (e v).1 ↔ 2 ≤ v.1 := by
    intro v
    constructor
    · intro hge
      by_contra hlt
      push Not at hlt
      have hv01 : v = ⟨0, h0_lt⟩ ∨ v = ⟨1, h1_lt⟩ := by
        by_cases hz : v.1 = 0
        · exact Or.inl (Fin.ext hz)
        · exact Or.inr (Fin.ext (by dsimp; omega))
      rcases hv01 with rfl | rfl
      · rw [h0] at hge; dsimp at hge; omega
      · rw [h1] at hge; dsimp at hge; omega
    · intro hge
      by_contra hlt
      push Not at hlt
      have hv01 : e v = ⟨0, h0_lt⟩ ∨ e v = ⟨1, h1_lt⟩ := by
        by_cases hz : (e v).1 = 0
        · exact Or.inl (Fin.ext hz)
        · exact Or.inr (Fin.ext (by dsimp; omega))
      rcases hv01 with hev | hev
      · have : v = ⟨0, h0_lt⟩ := e.injective (hev.trans h0.symm)
        subst this; dsimp at hge; omega
      · have : v = ⟨1, h1_lt⟩ := e.injective (hev.trans h1.symm)
        subst this; dsimp at hge; omega
  have hC₁_mem : ∀ u v : Fin w.n', s(u, v) ∈ C₁ ↔ s(e u, e v) ∈ w.C' := by
    intro u v
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨f, hf, hfeq⟩
      induction f using Sym2.ind with
      | _ a b =>
        have hpair : s(e.symm a, e.symm b) = s(u, v) := by simpa [Sym2.map_mk] using hfeq
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa using hf
        · simpa [Sym2.eq_swap] using hf
    · intro h
      refine Finset.mem_image.mpr ⟨s(e u, e v), h, ?_⟩
      simp [Sym2.map_mk]
  refine {
    n' := w.n'
    r₀ := w.r₀
    G' := G₁
    C' := C₁
    hr₀_ge := w.hr₀_ge
    hr₀_le_n' := w.hr₀_le_n'
    hr₀_le_two_Δ := w.hr₀_le_two_Δ
    hT_tight := w.hT_tight
    hT_bound := w.hT_bound
    hn'_bound := w.hn'_bound
    hhandshaking := w.hhandshaking
    hmaxDeg := ?_
    hclique := ?_
    hseed_mem := ?_
    hR₀_in := ?_
    hR₀_out := ?_
    hall_meet_R₀ := ?_
    hvertex_min := ?_
    houtside_to_S := ?_
    hmin_nbhd := ?_
  }
  · intro v
    calc G₁.degree v
        = w.G'.degree (e v) := by convert degree_comap_equiv w.G' e.symm v <;> rfl
      _ ≤ Δ := w.hmaxDeg (e v)
  · have hcard : C₁.card = w.C'.card :=
      Finset.card_image_of_injective w.C' (Sym2.map.injective e.symm.injective)
    refine ⟨by have := w.hclique.card_ge; omega, ?_, ?_⟩
    · intro f hf
      rcases Finset.mem_image.mp hf with ⟨f₀, hf₀, rfl⟩
      have hedge := w.hclique.subset_edges f₀ hf₀
      induction f₀ using Sym2.ind with
      | _ a b =>
        simpa [G₁, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj] using hedge
    · intro f₁ hf₁ f₂ hf₂
      rcases Finset.mem_image.mp hf₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hf₂ with ⟨a₂, ha₂, rfl⟩
      rcases w.hclique.pairwise_strong a₁ ha₁ a₂ ha₂ with ⟨u, v, hu, hv, huv⟩
      refine ⟨e.symm u, e.symm v, Sym2.mem_map.mpr ⟨u, hu, rfl⟩,
        Sym2.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
      rcases huv with rfl | hadj
      · exact Or.inl rfl
      · right; simpa [G₁, SimpleGraph.comap_adj] using hadj
  · rw [hC₁_mem, h0, h1]
    exact w.hseed_mem
  · intro v hv2 hvlt
    have h2 : 2 ≤ (e v).1 := (hge2 v).mpr hv2
    have hlt : (e v).1 < w.r₀ := (hR v).mpr hvlt
    rcases w.hR₀_in (e v) h2 hlt with ha | hb
    · left; simpa [G₁, SimpleGraph.comap_adj, h0] using ha
    · right; simpa [G₁, SimpleGraph.comap_adj, h1] using hb
  · intro v hvge
    have hge : w.r₀ ≤ (e v).1 := by
      by_contra hlt
      push Not at hlt
      have := (hR v).mp hlt
      omega
    have hno := w.hR₀_out (e v) hge
    constructor
    · intro hadj; apply hno.1; simpa [G₁, SimpleGraph.comap_adj, h0] using hadj
    · intro hadj; apply hno.2; simpa [G₁, SimpleGraph.comap_adj, h1] using hadj
  · intro f hf
    rcases Finset.mem_image.mp hf with ⟨f₀, hf₀, rfl⟩
    rcases w.hall_meet_R₀ f₀ hf₀ with ⟨u, hu, hult⟩
    exact ⟨e.symm u, Sym2.mem_map.mpr ⟨u, hu, rfl⟩, (hR_symm u).mpr hult⟩
  · intro v
    rcases w.hvertex_min (e v) with ⟨f₀, hf₀, hv₀⟩
    exact ⟨Sym2.map e.symm f₀, Finset.mem_image.mpr ⟨f₀, hf₀, rfl⟩,
      Sym2.mem_map.mpr ⟨e v, hv₀, e.symm_apply_apply v⟩⟩
  · intro o ho
    have hge : w.r₀ ≤ (e o).1 := by
      by_contra hlt; push Not at hlt
      have := (hR o).mp hlt; omega
    rcases w.houtside_to_S (e o) hge with ⟨s, hs2, hslt, hso⟩
    refine ⟨e.symm s, ?_, (hR_symm s).mpr hslt, ?_⟩
    · have := (hge2 (e.symm s)).mp (by simpa using hs2)
      exact this
    · rw [hC₁_mem]; simpa using hso
  · intro u v huv
    have huv' : s(e u, e v) ∈ w.C' := (hC₁_mem u v).mp huv
    have hcard := card_union_neighborFinset_comap_equiv w.G' e.symm u v
    simpa [G₁] using hcard.symm ▸ w.hmin_nbhd (e u) (e v) huv'

/-! ### Symmetry-Broken Witness (SB1 + SB2) -/

/-- A `ReducedWitness` further sorted by SB1 (on `S`) and SB2 (on `O`). -/
structure SortedWitness (Δ T : ℕ) extends ReducedWitness Δ T where
  hSB1_0 : ∀ s : ℕ, (hs : 3 + s < r₀) →
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ⟨3 + s, by have := hr₀_le_n'; omega⟩ →
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ⟨2 + s, by have := hr₀_le_n'; omega⟩
  hSB1_1 : ∀ s : ℕ, (hs : 3 + s < r₀) →
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ⟨2 + s, by have := hr₀_le_n'; omega⟩ →
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ⟨3 + s, by have := hr₀_le_n'; omega⟩ →
    G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ⟨3 + s, by have := hr₀_le_n'; omega⟩ →
    G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ⟨2 + s, by have := hr₀_le_n'; omega⟩
  hSB2 : ∀ o : ℕ, (ho : r₀ + o + 1 < n') →
    lexGeBool
      ((List.range (r₀ - 2)).map fun s =>
        if hs : 2 + s < n' then decide (G'.Adj ⟨2 + s, hs⟩ ⟨r₀ + o, by omega⟩) else false)
      ((List.range (r₀ - 2)).map fun s =>
        if hs : 2 + s < n' then decide (G'.Adj ⟨2 + s, hs⟩ ⟨r₀ + o + 1, ho⟩) else false)

/-- Invariant-preserving version of `sort_reduced_witness`. -/
theorem sort_reduced_witness_inv {Δ T : ℕ} (w : ReducedWitness Δ T)
    (P : ∀ {W : Type}, SimpleGraph W → Prop)
    (hP : ∀ e : Equiv.Perm (Fin w.n'), P w.G' → P (w.G'.comap e))
    (hwP : P w.G') :
    ∃ w' : SortedWitness Δ T, w'.n' = w.n' ∧ w'.r₀ = w.r₀ ∧ P w'.G' := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  -- Stage 1: Sort S = [2, r₀) by keyS(i) = 2*e(0, 2+i) + e(1, 2+i)
  let keyS : Fin (w.r₀ - 2) → ℕ := fun i =>
    (if w.G'.Adj ⟨0, h0_lt⟩ ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ then 2 else 0) +
    (if w.G'.Adj ⟨1, h1_lt⟩ ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ then 1 else 0)
  obtain ⟨πS, hπS⟩ := exists_perm_antitone keyS
  let eS : Equiv.Perm (Fin w.n') := liftBlockPerm 2 w.r₀ w.n' w.hr₀_ge w.hr₀_le_n' πS
  have heS0 : eS ⟨0, h0_lt⟩ = ⟨0, h0_lt⟩ := liftBlockPerm_apply_of_lt _ _ _ (by dsimp; omega)
  have heS1 : eS ⟨1, h1_lt⟩ = ⟨1, h1_lt⟩ := liftBlockPerm_apply_of_lt _ _ _ (by dsimp; omega)
  have heSR : ∀ v : Fin w.n', (eS v).1 < w.r₀ ↔ v.1 < w.r₀ := by
    intro v
    have hge : w.r₀ ≤ (eS v).1 ↔ w.r₀ ≤ v.1 := liftBlockPerm_ge_b_iff w.hr₀_ge w.hr₀_le_n' πS v
    constructor <;> intro h <;> by_contra hc <;> push Not at hc
    · exact absurd (hge.mpr hc) (by omega)
    · exact absurd (hge.mp hc) (by omega)
  let G₁ : SimpleGraph (Fin w.n') := w.G'.comap eS
  have hG1_SB1_0 : ∀ s : ℕ, (hs : 3 + s < w.r₀) →
      G₁.Adj ⟨0, h0_lt⟩ ⟨3 + s, by have := w.hr₀_le_n'; omega⟩ →
      G₁.Adj ⟨0, h0_lt⟩ ⟨2 + s, by have := w.hr₀_le_n'; omega⟩ := by
    intro s hs hadj
    let i : Fin (w.r₀ - 2) := ⟨s, by omega⟩
    let j : Fin (w.r₀ - 2) := ⟨s + 1, by omega⟩
    have hij : i ≤ j := by simp [i, j, Fin.le_def]
    have hle := hπS i j hij
    have he_i : eS ⟨2 + s, by have := w.hr₀_le_n'; omega⟩ =
        ⟨2 + (πS i).1, by have := (πS i).2; have := w.hr₀_le_n'; omega⟩ :=
      liftBlockPerm_apply_in w.hr₀_ge w.hr₀_le_n' πS i
    have he_j : eS ⟨3 + s, by have := w.hr₀_le_n'; omega⟩ =
        ⟨2 + (πS j).1, by have := (πS j).2; have := w.hr₀_le_n'; omega⟩ := by
      have h3 : (⟨3 + s, by have := w.hr₀_le_n'; omega⟩ : Fin w.n') =
          ⟨2 + j.1, by have := j.2; have := w.hr₀_le_n'; omega⟩ := by
        apply Fin.ext; dsimp [j]; omega
      rw [h3]
      exact liftBlockPerm_apply_in w.hr₀_ge w.hr₀_le_n' πS j
    change w.G'.Adj (eS _) (eS _) at hadj ⊢
    rw [heS0, he_j] at hadj
    rw [heS0, he_i]
    dsimp only [keyS] at hle
    rw [if_pos hadj] at hle
    by_contra hno
    rw [if_neg hno] at hle
    split_ifs at hle <;> omega
  have hG1_SB1_1 : ∀ s : ℕ, (hs : 3 + s < w.r₀) →
      G₁.Adj ⟨0, h0_lt⟩ ⟨2 + s, by have := w.hr₀_le_n'; omega⟩ →
      G₁.Adj ⟨0, h0_lt⟩ ⟨3 + s, by have := w.hr₀_le_n'; omega⟩ →
      G₁.Adj ⟨1, h1_lt⟩ ⟨3 + s, by have := w.hr₀_le_n'; omega⟩ →
      G₁.Adj ⟨1, h1_lt⟩ ⟨2 + s, by have := w.hr₀_le_n'; omega⟩ := by
    intro s hs h0s h0s1 h1s1
    let i : Fin (w.r₀ - 2) := ⟨s, by omega⟩
    let j : Fin (w.r₀ - 2) := ⟨s + 1, by omega⟩
    have hij : i ≤ j := by simp [i, j, Fin.le_def]
    have hle := hπS i j hij
    have he_i : eS ⟨2 + s, by have := w.hr₀_le_n'; omega⟩ =
        ⟨2 + (πS i).1, by have := (πS i).2; have := w.hr₀_le_n'; omega⟩ :=
      liftBlockPerm_apply_in w.hr₀_ge w.hr₀_le_n' πS i
    have he_j : eS ⟨3 + s, by have := w.hr₀_le_n'; omega⟩ =
        ⟨2 + (πS j).1, by have := (πS j).2; have := w.hr₀_le_n'; omega⟩ := by
      have h3 : (⟨3 + s, by have := w.hr₀_le_n'; omega⟩ : Fin w.n') =
          ⟨2 + j.1, by have := j.2; have := w.hr₀_le_n'; omega⟩ := by
        apply Fin.ext; dsimp [j]; omega
      rw [h3]
      exact liftBlockPerm_apply_in w.hr₀_ge w.hr₀_le_n' πS j
    change w.G'.Adj (eS _) (eS _) at h0s h0s1 h1s1 ⊢
    rw [heS0, he_i] at h0s
    rw [heS0, he_j] at h0s1
    rw [heS1, he_j] at h1s1
    rw [heS1, he_i]
    dsimp only [keyS] at hle
    rw [if_pos h0s, if_pos h0s1, if_pos h1s1] at hle
    by_contra hno
    rw [if_neg hno] at hle
    omega
  -- Stage 2: Sort O = [r₀, n') by binary value of incidence vector to S in G₁
  let vecO : Fin (w.n' - w.r₀) → List Bool := fun o =>
    (List.range (w.r₀ - 2)).map fun s =>
      if hs : 2 + s < w.n' then
        decide (G₁.Adj ⟨2 + s, hs⟩ ⟨w.r₀ + o.1, by have := o.2; omega⟩)
      else false
  let keyO : Fin (w.n' - w.r₀) → ℕ := fun o => boolListVal (vecO o)
  obtain ⟨πO, hπO⟩ := exists_perm_antitone keyO
  let eO : Equiv.Perm (Fin w.n') := liftBlockPerm w.r₀ w.n' w.n' w.hr₀_le_n' le_rfl πO
  have heO_lt : ∀ v : Fin w.n', v.1 < w.r₀ → eO v = v := fun v hv =>
    liftBlockPerm_apply_of_lt w.hr₀_le_n' le_rfl πO hv
  have heO0 : eO ⟨0, h0_lt⟩ = ⟨0, h0_lt⟩ := heO_lt _ (by dsimp; have := w.hr₀_ge; omega)
  have heO1 : eO ⟨1, h1_lt⟩ = ⟨1, h1_lt⟩ := heO_lt _ (by dsimp; have := w.hr₀_ge; omega)
  have heOR : ∀ v : Fin w.n', (eO v).1 < w.r₀ ↔ v.1 < w.r₀ :=
    liftBlockPerm_lt_a_iff w.hr₀_le_n' le_rfl πO
  -- Compose e := eO.trans eS (so (e v) = eS (eO v), and w.G'.comap e = G₁.comap eO)
  let e : Equiv.Perm (Fin w.n') := eO.trans eS
  have he0 : e ⟨0, h0_lt⟩ = ⟨0, h0_lt⟩ := by simp [e, Equiv.trans_apply, heO0, heS0]
  have he1 : e ⟨1, h1_lt⟩ = ⟨1, h1_lt⟩ := by simp [e, Equiv.trans_apply, heO1, heS1]
  have heR : ∀ v : Fin w.n', (e v).1 < w.r₀ ↔ v.1 < w.r₀ := fun v =>
    (heSR (eO v)).trans (heOR v)
  let G₂ : SimpleGraph (Fin w.n') := w.G'.comap e
  have hG2_eq : ∀ u v : Fin w.n', G₂.Adj u v ↔ G₁.Adj (eO u) (eO v) := fun _ _ => Iff.rfl
  have hG2_SB1_0 : ∀ s : ℕ, (hs : 3 + s < w.r₀) →
      G₂.Adj ⟨0, h0_lt⟩ ⟨3 + s, by have := w.hr₀_le_n'; omega⟩ →
      G₂.Adj ⟨0, h0_lt⟩ ⟨2 + s, by have := w.hr₀_le_n'; omega⟩ := by
    intro s hs hadj
    have h2lt : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
    have h3lt : 3 + s < w.n' := by have := w.hr₀_le_n'; omega
    have h2 : eO ⟨2 + s, h2lt⟩ = ⟨2 + s, h2lt⟩ := heO_lt _ (by dsimp; omega)
    have h3 : eO ⟨3 + s, h3lt⟩ = ⟨3 + s, h3lt⟩ := heO_lt _ (by dsimp; omega)
    rw [hG2_eq, heO0, h3] at hadj
    rw [hG2_eq, heO0, h2]
    exact hG1_SB1_0 s hs hadj
  have hG2_SB1_1 : ∀ s : ℕ, (hs : 3 + s < w.r₀) →
      G₂.Adj ⟨0, h0_lt⟩ ⟨2 + s, by have := w.hr₀_le_n'; omega⟩ →
      G₂.Adj ⟨0, h0_lt⟩ ⟨3 + s, by have := w.hr₀_le_n'; omega⟩ →
      G₂.Adj ⟨1, h1_lt⟩ ⟨3 + s, by have := w.hr₀_le_n'; omega⟩ →
      G₂.Adj ⟨1, h1_lt⟩ ⟨2 + s, by have := w.hr₀_le_n'; omega⟩ := by
    intro s hs h0s h0s1 h1s1
    have h2lt : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
    have h3lt : 3 + s < w.n' := by have := w.hr₀_le_n'; omega
    have h2 : eO ⟨2 + s, h2lt⟩ = ⟨2 + s, h2lt⟩ := heO_lt _ (by dsimp; omega)
    have h3 : eO ⟨3 + s, h3lt⟩ = ⟨3 + s, h3lt⟩ := heO_lt _ (by dsimp; omega)
    rw [hG2_eq, heO0, h2] at h0s
    rw [hG2_eq, heO0, h3] at h0s1
    rw [hG2_eq, heO1, h3] at h1s1
    rw [hG2_eq, heO1, h2]
    exact hG1_SB1_1 s hs h0s h0s1 h1s1
  have hG2_SB2 : ∀ o : ℕ, (ho : w.r₀ + o + 1 < w.n') →
      lexGeBool
        ((List.range (w.r₀ - 2)).map fun s =>
          if hs : 2 + s < w.n' then decide (G₂.Adj ⟨2 + s, hs⟩ ⟨w.r₀ + o, by omega⟩) else false)
        ((List.range (w.r₀ - 2)).map fun s =>
          if hs : 2 + s < w.n' then decide (G₂.Adj ⟨2 + s, hs⟩ ⟨w.r₀ + o + 1, ho⟩) else false) := by
    intro o ho
    let i : Fin (w.n' - w.r₀) := ⟨o, by omega⟩
    let j : Fin (w.n' - w.r₀) := ⟨o + 1, by omega⟩
    have hij : i ≤ j := by simp [i, j, Fin.le_def]
    have hle : boolListVal (vecO (πO j)) ≤ boolListVal (vecO (πO i)) := hπO i j hij
    have hlen : (vecO (πO i)).length = (vecO (πO j)).length := by simp [vecO]
    have hlex : lexGeBool (vecO (πO i)) (vecO (πO j)) :=
      (boolListVal_le_iff_lexGeBool hlen).mp hle
    have hvec_i :
        ((List.range (w.r₀ - 2)).map fun s =>
          if hs : 2 + s < w.n' then decide (G₂.Adj ⟨2 + s, hs⟩ ⟨w.r₀ + o, by omega⟩) else false) =
        vecO (πO i) := by
      refine List.map_congr_left fun s hs => ?_
      have hslt : s < w.r₀ - 2 := List.mem_range.mp hs
      have h2lt : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
      have heS_fix : eO ⟨2 + s, h2lt⟩ = ⟨2 + s, h2lt⟩ := heO_lt _ (by dsimp; omega)
      have he_i : eO ⟨w.r₀ + o, by omega⟩ =
          ⟨w.r₀ + (πO i).1, by have := (πO i).2; omega⟩ :=
        liftBlockPerm_apply_in w.hr₀_le_n' le_rfl πO i
      simp only [dif_pos h2lt]
      exact decide_eq_decide.mpr (by rw [hG2_eq, heS_fix, he_i])
    have hvec_j :
        ((List.range (w.r₀ - 2)).map fun s =>
          if hs : 2 + s < w.n' then decide (G₂.Adj ⟨2 + s, hs⟩ ⟨w.r₀ + o + 1, ho⟩) else false) =
        vecO (πO j) := by
      refine List.map_congr_left fun s hs => ?_
      have hslt : s < w.r₀ - 2 := List.mem_range.mp hs
      have h2lt : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
      have heS_fix : eO ⟨2 + s, h2lt⟩ = ⟨2 + s, h2lt⟩ := heO_lt _ (by dsimp; omega)
      have he_j : eO ⟨w.r₀ + o + 1, ho⟩ =
          ⟨w.r₀ + (πO j).1, by have := (πO j).2; omega⟩ := by
        have hidx : (⟨w.r₀ + o + 1, ho⟩ : Fin w.n') =
            ⟨w.r₀ + j.1, by have := j.2; omega⟩ := by
          apply Fin.ext; dsimp [j]; omega
        rw [hidx]
        exact liftBlockPerm_apply_in w.hr₀_le_n' le_rfl πO j
      simp only [dif_pos h2lt]
      exact decide_eq_decide.mpr (by rw [hG2_eq, heS_fix, he_j])
    rw [hvec_i, hvec_j]
    exact hlex
  refine ⟨{
    toReducedWitness := transportWitness w e he0 he1 heR
    hSB1_0 := hG2_SB1_0
    hSB1_1 := hG2_SB1_1
    hSB2 := hG2_SB2
  }, rfl, rfl, hP e hwP⟩

/-- Step 8: Apply independent permutations of `S` (SB1) and `O` (SB2) to any `ReducedWitness`. -/
theorem sort_reduced_witness {Δ T : ℕ} (w : ReducedWitness Δ T) :
    Nonempty (SortedWitness Δ T) :=
  let ⟨w', _⟩ := sort_reduced_witness_inv w (fun {_W} _ => True) (fun _ _ => trivial) trivial
  ⟨w'⟩

/-! ### Part 2: Base Truth Assignment and Core Clause Soundness -/

/-- Canonical truth assignment for base edge/clique variables `< baseTop n`. -/
noncomputable def baseAssign (n : ℕ) (G : SimpleGraph (Fin n)) (C : Finset (Sym2 (Fin n)))
    (v : ℕ) : Bool :=
  if v = 0 then false
  else if v ≤ n * n then
    let idx := v - 1
    let a := idx / n
    let b := idx % n
    if h : a < n ∧ b < n then decide (G.Adj ⟨a, h.1⟩ ⟨b, h.2⟩) else false
  else if v ≤ 2 * n * n then
    let idx := v - n * n - 1
    let a := idx / n
    let b := idx % n
    if h : a < n ∧ b < n then decide (s(⟨a, h.1⟩, ⟨b, h.2⟩) ∈ C) else false
  else false

private lemma div_mod_pair {n a b : ℕ} (hb : b < n) :
    (a * n + b) / n = a ∧ (a * n + b) % n = b := by
  have hn : 0 < n := by omega
  have hcomm : a * n + b = b + n * a := by ring
  rw [hcomm]
  exact ⟨by rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add],
         by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]⟩

lemma evalLit_eLit_baseAssign {n u v : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Sym2 (Fin n)))
    (hu : u < n) (hv : v < n) :
    evalLit (baseAssign n G C) (eLit n u v) = decide (G.Adj ⟨u, hu⟩ ⟨v, hv⟩) := by
  unfold eLit
  rw [evalLit_pos _ (eVar_pos n u v)]
  have hpos : eVar n u v ≠ 0 := Nat.ne_of_gt (eVar_pos n u v)
  have hle : eVar n u v ≤ n * n := eVar_le n u v hu hv
  simp only [baseAssign, if_neg hpos, if_pos hle]
  unfold eVar
  by_cases hlt : u < v
  · rw [if_pos hlt]
    obtain ⟨hd, hm⟩ := div_mod_pair (a := u) hv
    have hd' : (u * n + v + 1 - 1) / n = u := by simpa using hd
    have hm' : (u * n + v + 1 - 1) % n = v := by simpa using hm
    have hcond : (u * n + v + 1 - 1) / n < n ∧ (u * n + v + 1 - 1) % n < n := by
      rw [hd', hm']; exact ⟨hu, hv⟩
    rw [dif_pos hcond]
    exact decide_eq_decide.mpr (by
      have h1 : (⟨(u * n + v + 1 - 1) / n, hcond.1⟩ : Fin n) = ⟨u, hu⟩ := Fin.ext hd'
      have h2 : (⟨(u * n + v + 1 - 1) % n, hcond.2⟩ : Fin n) = ⟨v, hv⟩ := Fin.ext hm'
      rw [h1, h2])
  · rw [if_neg hlt]
    obtain ⟨hd, hm⟩ := div_mod_pair (a := v) hu
    have hd' : (v * n + u + 1 - 1) / n = v := by simpa using hd
    have hm' : (v * n + u + 1 - 1) % n = u := by simpa using hm
    have hcond : (v * n + u + 1 - 1) / n < n ∧ (v * n + u + 1 - 1) % n < n := by
      rw [hd', hm']; exact ⟨hv, hu⟩
    rw [dif_pos hcond]
    exact decide_eq_decide.mpr (by
      have h1 : (⟨(v * n + u + 1 - 1) / n, hcond.1⟩ : Fin n) = ⟨v, hv⟩ := Fin.ext hd'
      have h2 : (⟨(v * n + u + 1 - 1) % n, hcond.2⟩ : Fin n) = ⟨u, hu⟩ := Fin.ext hm'
      rw [h1, h2, G.adj_comm])

lemma evalLit_cLit_baseAssign {n u v : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Sym2 (Fin n)))
    (hu : u < n) (hv : v < n) :
    evalLit (baseAssign n G C) (cLit n u v) = decide (s(⟨u, hu⟩, ⟨v, hv⟩) ∈ C) := by
  unfold cLit
  rw [evalLit_pos _ (cVar_pos n u v)]
  have hpos : cVar n u v ≠ 0 := Nat.ne_of_gt (cVar_pos n u v)
  have hgt : ¬ (cVar n u v ≤ n * n) := by unfold cVar; split_ifs <;> omega
  have hle : cVar n u v ≤ 2 * n * n := cVar_le n u v hu hv
  simp only [baseAssign, if_neg hpos, if_neg hgt, if_pos hle]
  unfold cVar
  by_cases hlt : u < v
  · rw [if_pos hlt]
    obtain ⟨hd, hm⟩ := div_mod_pair (a := u) hv
    have hsub : n * n + (u * n + v + 1) - n * n - 1 = u * n + v := by omega
    have hd' : (n * n + (u * n + v + 1) - n * n - 1) / n = u := by rw [hsub]; exact hd
    have hm' : (n * n + (u * n + v + 1) - n * n - 1) % n = v := by rw [hsub]; exact hm
    have hcond : (n * n + (u * n + v + 1) - n * n - 1) / n < n ∧
        (n * n + (u * n + v + 1) - n * n - 1) % n < n := by
      rw [hd', hm']; exact ⟨hu, hv⟩
    rw [dif_pos hcond]
    exact decide_eq_decide.mpr (by
      have h1 : (⟨(n * n + (u * n + v + 1) - n * n - 1) / n, hcond.1⟩ : Fin n) = ⟨u, hu⟩ := Fin.ext hd'
      have h2 : (⟨(n * n + (u * n + v + 1) - n * n - 1) % n, hcond.2⟩ : Fin n) = ⟨v, hv⟩ := Fin.ext hm'
      rw [h1, h2])
  · rw [if_neg hlt]
    obtain ⟨hd, hm⟩ := div_mod_pair (a := v) hu
    have hsub : n * n + (v * n + u + 1) - n * n - 1 = v * n + u := by omega
    have hd' : (n * n + (v * n + u + 1) - n * n - 1) / n = v := by rw [hsub]; exact hd
    have hm' : (n * n + (v * n + u + 1) - n * n - 1) % n = u := by rw [hsub]; exact hm
    have hcond : (n * n + (v * n + u + 1) - n * n - 1) / n < n ∧
        (n * n + (v * n + u + 1) - n * n - 1) % n < n := by
      rw [hd', hm']; exact ⟨hv, hu⟩
    rw [dif_pos hcond]
    exact decide_eq_decide.mpr (by
      have h1 : (⟨(n * n + (v * n + u + 1) - n * n - 1) / n, hcond.1⟩ : Fin n) = ⟨v, hv⟩ := Fin.ext hd'
      have h2 : (⟨(n * n + (v * n + u + 1) - n * n - 1) % n, hcond.2⟩ : Fin n) = ⟨u, hu⟩ := Fin.ext hm'
      rw [h1, h2, Sym2.eq_swap])

/-! ### Validity of `coreClauses` and `cnfGen` -/

lemma coreClauses_valid {n r₀ : ℕ} (hr₀_ge : 2 ≤ r₀) (hr₀_le : r₀ ≤ n) :
    ValidCNF (baseTop n) (coreClauses n r₀) := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  intro c hc
  unfold coreClauses at hc
  simp only [List.mem_append] at hc
  rcases hc with (((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact eLit_valid h0 h1
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact cLit_valid h0 h1
  · rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
    have hs' : s < r₀ - 2 := List.mem_range.mp hs
    intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact eLit_valid h0 (by omega)
    · exact eLit_valid h1 (by omega)
  · rcases List.mem_flatMap.mp hc with ⟨o, ho, hc⟩
    have ho' : o < n - r₀ := List.mem_range.mp ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact (eLit_valid h0 (by omega)).neg
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl; exact (eLit_valid h1 (by omega)).neg
  · rcases List.mem_map.mp hc with ⟨⟨u, v⟩, huv, rfl⟩
    have ⟨hu, huv', hv⟩ := mem_cpairs_iff.mp huv
    intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact (cLit_valid (by omega) hv).neg
    · exact eLit_valid (by omega) hv
  · rcases List.mem_map.mp hc with ⟨o, ho, rfl⟩
    have ho' : o < n - r₀ := List.mem_range.mp ho
    intro l hl
    rcases List.mem_map.mp hl with ⟨s, hs, rfl⟩
    have hs' : s < r₀ - 2 := List.mem_range.mp hs
    exact cLit_valid (by omega) (by omega)
  · rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
    have hs' : s < r₀ - 2 := List.mem_range.mp hs
    intro l hl
    rcases List.mem_map.mp hl with ⟨w, hw, rfl⟩
    have hw' : w < n := List.mem_range.mp (List.mem_filter.mp hw).1
    exact cLit_valid (by omega) hw'
  · rcases List.mem_flatMap.mp hc with ⟨⟨⟨a, b⟩, ⟨x, y⟩⟩, hpair, hc⟩
    have ⟨hab, hxy⟩ := mem_orderedPairs hpair
    have ⟨ha, _, hb⟩ := mem_cpairs_iff.mp hab
    have ⟨hx, _, hy⟩ := mem_cpairs_iff.mp hxy
    dsimp only at hc
    split_ifs at hc with hdisj
    · simp only [List.mem_singleton] at hc; subst hc
      intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (cLit_valid (by omega) hb).neg
      · exact (cLit_valid (by omega) hy).neg
      · exact eLit_valid (by omega) (by omega)
      · exact eLit_valid (by omega) hy
      · exact eLit_valid hb (by omega)
      · exact eLit_valid hb hy
    · simp at hc
  · rcases List.mem_flatMap.mp hc with ⟨s, hs, hc⟩
    have hs' : s < r₀ - 3 := List.mem_range.mp hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact eLit_valid h0 (by omega)
      · exact (eLit_valid h0 (by omega)).neg
    · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact (eLit_valid h0 (by omega)).neg
      · exact (eLit_valid h0 (by omega)).neg
      · exact eLit_valid h1 (by omega)
      · exact (eLit_valid h1 (by omega)).neg

lemma degLits_valid {n r₀ u : ℕ} (hu : u < n) :
    ∀ l ∈ degLits n r₀ u, ValidLit (baseTop n) l := by
  intro l hl
  rcases List.mem_map.mp hl with ⟨v, hv, rfl⟩
  have hv' : v < n := List.mem_range.mp (List.mem_filter.mp hv).1
  exact eLit_valid hu hv'

lemma cpairs_cLit_valid {n r₀ : ℕ} (hr₀_le : r₀ ≤ n) :
    ∀ l ∈ (cpairs n r₀).map (fun (u, v) => cLit n u v), ValidLit (baseTop n) l := by
  intro l hl
  rcases List.mem_map.mp hl with ⟨⟨u, v⟩, huv, rfl⟩
  have ⟨hu, _, hv⟩ := mem_cpairs_iff.mp huv
  exact cLit_valid (by omega) hv

/-- Every literal in `(cnfGen n r₀ D T).1` lies in `[1, (cnfGen n r₀ D T).2)`. -/
theorem cnfGen_valid {n r₀ D T : ℕ} (hr₀_ge : 2 ≤ r₀) (hr₀_le : r₀ ≤ n) :
    baseTop n ≤ (cnfGen n r₀ D T).2 ∧ ValidCNF (cnfGen n r₀ D T).2 (cnfGen n r₀ D T).1 := by
  unfold cnfGen
  dsimp only
  let degBlocks : List (ℕ → CNF × ℕ) :=
    (List.range n).map fun u => fun top => atMostSeq (degLits n r₀ u) D top
  let cliqueBlock : ℕ → CNF × ℕ :=
    fun top => atLeastSeq ((cpairs n r₀).map fun (u, v) => cLit n u v) T top
  let sb2Blocks : List (ℕ → CNF × ℕ) :=
    (List.range (n - r₀ - 1)).map fun o => fun top =>
      let xs := (List.range (r₀ - 2)).map fun s => eLit n (2 + s) (r₀ + o)
      let ys := (List.range (r₀ - 2)).map fun s => eLit n (2 + s) (r₀ + o + 1)
      lexGeEnc xs ys top
  -- Use chainBlocks_sound with a trivial dummy proof? Even cleaner: direct induction on blocks!
  have hblock_val : ∀ (blocks : List (ℕ → CNF × ℕ)) (top : ℕ), baseTop n ≤ top →
      (∀ b ∈ blocks, ∀ t, baseTop n ≤ t → t ≤ (b t).2 ∧ ValidCNF (b t).2 (b t).1) →
      top ≤ (chainBlocks blocks top).2 ∧ ValidCNF (chainBlocks blocks top).2 (chainBlocks blocks top).1 := by
    intro blocks
    induction blocks with
    | nil => intro top _ _; exact ⟨le_rfl, fun c hc => by simp [chainBlocks] at hc⟩
    | cons b bs ih =>
      intro top htop hb
      have ⟨ht1, hv1⟩ := hb b (by simp) top htop
      have ⟨ht2, hv2⟩ := ih (b top).2 (le_trans htop ht1)
        (fun b' hb' => hb b' (List.mem_cons_of_mem b hb'))
      refine ⟨le_trans ht1 ht2, ?_⟩
      dsimp only [chainBlocks]
      exact (hv1.mono ht2).append hv2
  have haux := hblock_val (degBlocks ++ [cliqueBlock] ++ sb2Blocks) (baseTop n) le_rfl (by
    intro b hb t ht
    have ht1 : 1 ≤ t := by unfold baseTop at ht; omega
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with (hb | rfl) | hb
    · rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
      have hu' : u < n := List.mem_range.mp hu
      exact ⟨atMostSeq_base_le _ _ _,
        atMostSeq_valid ht1 (fun l hl => (degLits_valid hu' l hl).mono ht)⟩
    · exact ⟨atLeastSeq_base_le _ _ _,
        atLeastSeq_valid ht1 (fun l hl => (cpairs_cLit_valid hr₀_le l hl).mono ht)⟩
    · rcases List.mem_map.mp hb with ⟨o, ho, rfl⟩
      have ho' : o < n - r₀ - 1 := List.mem_range.mp ho
      refine ⟨lexGeEnc_base_le _ _ _, lexGeEnc_valid ht1 (by simp) ?_ ?_⟩
      · intro l hl
        rcases List.mem_map.mp hl with ⟨s, hs, rfl⟩
        have hs' : s < r₀ - 2 := List.mem_range.mp hs
        exact (eLit_valid (by omega) (by omega)).mono ht
      · intro l hl
        rcases List.mem_map.mp hl with ⟨s, hs, rfl⟩
        have hs' : s < r₀ - 2 := List.mem_range.mp hs
        exact (eLit_valid (by omega) (by omega)).mono ht)
  exact ⟨haux.1, ((coreClauses_valid hr₀_ge hr₀_le).mono haux.1).append haux.2⟩

/-- DIMACS header validity for `cnf n r₀`: every literal has `1 ≤ l.natAbs ≤ cnfNumVars n r₀`. -/
theorem cnf_valid {n r₀ : ℕ} (hr₀_ge : 2 ≤ r₀) (hr₀_le : r₀ ≤ n) :
    ValidCNF (cnfNumVars n r₀ + 1) (cnf n r₀) := by
  have ⟨hle, hval⟩ := cnfGen_valid (D := 5) (T := 30) hr₀_ge hr₀_le
  have hpos : 1 ≤ (cnfGen n r₀ 5 30).2 := by unfold baseTop at hle; omega
  have heq : cnfNumVars n r₀ + 1 = (cnfGen n r₀ 5 30).2 := by
    unfold cnfNumVars; omega
  rw [heq]
  exact hval

/-! ### Part 3: Soundness of `coreClauses`, Degree / Clique / SB2 Counts, and Full `cnfGen` -/

lemma coreClauses_sound {Δ T : ℕ} (w : SortedWitness Δ T) :
    evalCNF (baseAssign w.n' w.G' w.C') (coreClauses w.n' w.r₀) = true := by
  let σ := baseAssign w.n' w.G' w.C'
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  rw [evalCNF_iff]
  intro c hc
  unfold coreClauses at hc
  simp only [List.mem_append] at hc
  rcases hc with (((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc)
  · -- (a) anchor edge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [evalClause_iff]
      refine ⟨eLit w.n' 0 1, by simp, ?_⟩
      rw [evalLit_eLit_baseAssign w.G' w.C' h0_lt h1_lt]
      have hadj : w.G'.Adj ⟨0, h0_lt⟩ ⟨1, h1_lt⟩ :=
        (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem)
      simp [hadj]
    · rw [evalClause_iff]
      refine ⟨cLit w.n' 0 1, by simp, ?_⟩
      rw [evalLit_cLit_baseAssign w.G' w.C' h0_lt h1_lt]
      simp [w.hseed_mem]
  · -- (b) s ∈ S: e(0, s) ∨ e(1, s)
    rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
    have hs' : s < w.r₀ - 2 := List.mem_range.mp hs
    have hlt : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
    rw [evalClause_iff]
    rcases w.hR₀_in ⟨2 + s, hlt⟩ (by dsimp; omega) (by dsimp; omega) with h0s | h1s
    · exact ⟨eLit w.n' 0 (2 + s), by simp, by
        rw [evalLit_eLit_baseAssign w.G' w.C' h0_lt hlt]; simp [h0s]⟩
    · exact ⟨eLit w.n' 1 (2 + s), by simp, by
        rw [evalLit_eLit_baseAssign w.G' w.C' h1_lt hlt]; simp [h1s]⟩
  · -- (c) o ∈ O: ¬e(0, o), ¬e(1, o)
    rcases List.mem_flatMap.mp hc with ⟨o, ho, hc⟩
    have ho' : o < w.n' - w.r₀ := List.mem_range.mp ho
    have hlt : w.r₀ + o < w.n' := by omega
    have hno := w.hR₀_out ⟨w.r₀ + o, hlt⟩ (by dsimp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [evalClause_iff]
      refine ⟨-(eLit w.n' 0 (w.r₀ + o)), by simp, ?_⟩
      rw [evalLit_neg _ (eLit_valid h0_lt hlt).ne_zero,
          evalLit_eLit_baseAssign w.G' w.C' h0_lt hlt]
      simp [hno.1]
    · rw [evalClause_iff]
      refine ⟨-(eLit w.n' 1 (w.r₀ + o)), by simp, ?_⟩
      rw [evalLit_neg _ (eLit_valid h1_lt hlt).ne_zero,
          evalLit_eLit_baseAssign w.G' w.C' h1_lt hlt]
      simp [hno.2]
  · -- (d) c(u, v) → e(u, v)
    rcases List.mem_map.mp hc with ⟨⟨u, v⟩, huv, rfl⟩
    have ⟨hu, _, hv⟩ := mem_cpairs_iff.mp huv
    have hu_lt : u < w.n' := by have := w.hr₀_le_n'; omega
    rw [evalClause_iff]
    by_cases hmem : s(⟨u, hu_lt⟩, ⟨v, hv⟩) ∈ w.C'
    · refine ⟨eLit w.n' u v, by simp, ?_⟩
      rw [evalLit_eLit_baseAssign w.G' w.C' hu_lt hv]
      have hadj : w.G'.Adj ⟨u, hu_lt⟩ ⟨v, hv⟩ :=
        (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hmem)
      simp [hadj]
    · refine ⟨-(cLit w.n' u v), by simp, ?_⟩
      rw [evalLit_neg _ (cLit_valid hu_lt hv).ne_zero,
          evalLit_cLit_baseAssign w.G' w.C' hu_lt hv]
      simp [hmem]
  · -- (e) o ∈ O: ∨_{s ∈ S} c(s, o)
    rcases List.mem_map.mp hc with ⟨o, ho, rfl⟩
    have ho' : o < w.n' - w.r₀ := List.mem_range.mp ho
    have holt : w.r₀ + o < w.n' := by omega
    rcases w.houtside_to_S ⟨w.r₀ + o, holt⟩ (by dsimp; omega) with ⟨s, hs2, hslt, hso⟩
    rw [evalClause_iff]
    refine ⟨cLit w.n' (2 + (s.1 - 2)) (w.r₀ + o),
      List.mem_map.mpr ⟨s.1 - 2, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    have hs_eq : (⟨2 + (s.1 - 2), by omega⟩ : Fin w.n') = s := by
      apply Fin.ext; dsimp; omega
    rw [evalLit_cLit_baseAssign w.G' w.C' (by omega) holt, hs_eq]
    simp [hso]
  · -- (e' / B2) s ∈ S: ∨_{w ≠ s} c(s, w)
    rcases List.mem_map.mp hc with ⟨s, hs, rfl⟩
    have hs' : s < w.r₀ - 2 := List.mem_range.mp hs
    have hslt : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
    rcases w.hvertex_min ⟨2 + s, hslt⟩ with ⟨e, heC, hse⟩
    obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
    have hadj : w.G'.Adj x y := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ heC)
    have hxy_ne : x ≠ y := w.G'.ne_of_adj hadj
    simp only [Sym2.mem_iff] at hse
    have hnbr : ∃ v : Fin w.n', v.1 ≠ 2 + s ∧ s(⟨2 + s, hslt⟩, v) ∈ w.C' := by
      rcases hse with hEq | hEq
      · refine ⟨y, ?_, hEq ▸ heC⟩
        intro hv; apply hxy_ne; apply Fin.ext; rw [hv, ← congrArg Fin.val hEq]
      · refine ⟨x, ?_, ?_⟩
        · intro hv; apply hxy_ne; apply Fin.ext; rw [hv, ← congrArg Fin.val hEq]
        · rw [Sym2.eq_swap]; exact hEq ▸ heC
    rcases hnbr with ⟨v, hvne, hsv⟩
    rw [evalClause_iff]
    refine ⟨cLit w.n' (2 + s) v.1,
      List.mem_map.mpr ⟨v.1, List.mem_filter.mpr ⟨List.mem_range.mpr v.2, by simpa using hvne⟩, rfl⟩, ?_⟩
    rw [evalLit_cLit_baseAssign w.G' w.C' hslt v.2]
    simp [hsv]
  · -- (h) strong clique adjacency on disjoint clique pairs
    rcases List.mem_flatMap.mp hc with ⟨⟨⟨a, b⟩, ⟨x, y⟩⟩, hpair, hc⟩
    have ⟨hab, hxy⟩ := mem_orderedPairs hpair
    have ⟨ha, _, hb⟩ := mem_cpairs_iff.mp hab
    have ⟨hx, _, hy⟩ := mem_cpairs_iff.mp hxy
    have ha_lt : a < w.n' := by have := w.hr₀_le_n'; omega
    have hx_lt : x < w.n' := by have := w.hr₀_le_n'; omega
    dsimp only at hc
    split_ifs at hc with hdisj
    · simp only [List.mem_singleton] at hc; subst hc
      rw [evalClause_iff]
      by_cases h1 : s(⟨a, ha_lt⟩, ⟨b, hb⟩) ∈ w.C'
      · by_cases h2 : s(⟨x, hx_lt⟩, ⟨y, hy⟩) ∈ w.C'
        · rcases w.hclique.pairwise_strong _ h1 _ h2 with ⟨p, q, hp, hq, hpq⟩
          simp only [Sym2.mem_iff] at hp hq
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · rcases hpq with heq | hadj
            · exact absurd (congrArg Fin.val heq) hdisj.1
            · exact ⟨eLit w.n' a x, by simp, by
                rw [evalLit_eLit_baseAssign w.G' w.C' ha_lt hx_lt]; simp [hadj]⟩
          · rcases hpq with heq | hadj
            · exact absurd (congrArg Fin.val heq) hdisj.2.1
            · exact ⟨eLit w.n' a y, by simp, by
                rw [evalLit_eLit_baseAssign w.G' w.C' ha_lt hy]; simp [hadj]⟩
          · rcases hpq with heq | hadj
            · exact absurd (congrArg Fin.val heq) hdisj.2.2.1
            · exact ⟨eLit w.n' b x, by simp, by
                rw [evalLit_eLit_baseAssign w.G' w.C' hb hx_lt]; simp [hadj]⟩
          · rcases hpq with heq | hadj
            · exact absurd (congrArg Fin.val heq) hdisj.2.2.2
            · exact ⟨eLit w.n' b y, by simp, by
                rw [evalLit_eLit_baseAssign w.G' w.C' hb hy]; simp [hadj]⟩
        · refine ⟨-(cLit w.n' x y), by simp, ?_⟩
          rw [evalLit_neg _ (cLit_valid hx_lt hy).ne_zero,
              evalLit_cLit_baseAssign w.G' w.C' hx_lt hy]
          simp [h2]
      · refine ⟨-(cLit w.n' a b), by simp, ?_⟩
        rw [evalLit_neg _ (cLit_valid ha_lt hb).ne_zero,
            evalLit_cLit_baseAssign w.G' w.C' ha_lt hb]
        simp [h1]
    · simp at hc
  · -- (SB1) sort of S
    rcases List.mem_flatMap.mp hc with ⟨s, hs, hc⟩
    have hs' : s < w.r₀ - 3 := List.mem_range.mp hs
    have h3lt : 3 + s < w.r₀ := by omega
    have h2n : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
    have h3n : 3 + s < w.n' := by have := w.hr₀_le_n'; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [evalClause_iff]
      by_cases h0s1 : w.G'.Adj ⟨0, h0_lt⟩ ⟨3 + s, h3n⟩
      · have h0s := w.hSB1_0 s h3lt h0s1
        exact ⟨eLit w.n' 0 (2 + s), by simp, by
          rw [evalLit_eLit_baseAssign w.G' w.C' h0_lt h2n]; simp [h0s]⟩
      · refine ⟨-(eLit w.n' 0 (3 + s)), by simp, ?_⟩
        rw [evalLit_neg _ (eLit_valid h0_lt h3n).ne_zero,
            evalLit_eLit_baseAssign w.G' w.C' h0_lt h3n]
        simp [h0s1]
    · rw [evalClause_iff]
      by_cases h0s : w.G'.Adj ⟨0, h0_lt⟩ ⟨2 + s, h2n⟩
      · by_cases h0s1 : w.G'.Adj ⟨0, h0_lt⟩ ⟨3 + s, h3n⟩
        · by_cases h1s1 : w.G'.Adj ⟨1, h1_lt⟩ ⟨3 + s, h3n⟩
          · have h1s := w.hSB1_1 s h3lt h0s h0s1 h1s1
            exact ⟨eLit w.n' 1 (2 + s), by simp, by
              rw [evalLit_eLit_baseAssign w.G' w.C' h1_lt h2n]; simp [h1s]⟩
          · refine ⟨-(eLit w.n' 1 (3 + s)), by simp, ?_⟩
            rw [evalLit_neg _ (eLit_valid h1_lt h3n).ne_zero,
                evalLit_eLit_baseAssign w.G' w.C' h1_lt h3n]
            simp [h1s1]
        · refine ⟨-(eLit w.n' 0 (3 + s)), by simp, ?_⟩
          rw [evalLit_neg _ (eLit_valid h0_lt h3n).ne_zero,
              evalLit_eLit_baseAssign w.G' w.C' h0_lt h3n]
          simp [h0s1]
      · refine ⟨-(eLit w.n' 0 (2 + s)), by simp, ?_⟩
        rw [evalLit_neg _ (eLit_valid h0_lt h2n).ne_zero,
            evalLit_eLit_baseAssign w.G' w.C' h0_lt h2n]
        simp [h0s]

/-- Degree count lemma: the number of true edge literals in `degLits n r₀ u` is at most `Δ`. -/
lemma countTrue_degLits_le {Δ T : ℕ} (w : SortedWitness Δ T) {u : ℕ} (hu : u < w.n') :
    countTrue (baseAssign w.n' w.G' w.C') (degLits w.n' w.r₀ u) ≤ Δ := by
  let σ := baseAssign w.n' w.G' w.C'
  let vs := (List.range w.n').filter fun v =>
    v ≠ u ∧ !((u < 2 && w.r₀ ≤ v) || (v < 2 && w.r₀ ≤ u))
  have hvs_nodup : vs.Nodup := (List.nodup_range).filter _
  let vsT := vs.filter fun v => evalLit σ (eLit w.n' u v)
  have hvsT_nodup : vsT.Nodup := hvs_nodup.filter _
  have hcnt : countTrue σ (degLits w.n' w.r₀ u) = vsT.length := by
    unfold countTrue degLits
    rw [List.filter_map, List.length_map]
    rfl
  rw [hcnt, ← List.toFinset_card_of_nodup hvsT_nodup]
  calc vsT.toFinset.card
      ≤ (w.G'.neighborFinset ⟨u, hu⟩).card := by
        refine Finset.card_le_card_of_injOn (fun v => if h : v < w.n' then ⟨v, h⟩ else ⟨u, hu⟩) ?_ ?_
        · intro v hv
          have hv' : v ∈ vsT := List.mem_toFinset.mp (Finset.mem_coe.mp hv)
          have ⟨hv_vs, htrue⟩ := List.mem_filter.mp hv'
          have hv_lt : v < w.n' := List.mem_range.mp (List.mem_filter.mp hv_vs).1
          dsimp only
          rw [dif_pos hv_lt]
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
          rw [evalLit_eLit_baseAssign w.G' w.C' hu hv_lt] at htrue
          exact of_decide_eq_true htrue
        · intro v₁ hv₁ v₂ hv₂ heq
          have hv1_lt : v₁ < w.n' :=
            List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hv₁))).1).1
          have hv2_lt : v₂ < w.n' :=
            List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hv₂))).1).1
          dsimp only at heq
          rw [dif_pos hv1_lt, dif_pos hv2_lt] at heq
          exact congrArg Fin.val heq
    _ = w.G'.degree ⟨u, hu⟩ := w.G'.card_neighborFinset_eq_degree ⟨u, hu⟩
    _ ≤ Δ := w.hmaxDeg ⟨u, hu⟩

/-- Clique size count lemma: at least `T` literals in `cpairs` are true under `baseAssign`. -/
lemma countTrue_cpairs_ge {Δ T : ℕ} (w : SortedWitness Δ T) :
    T ≤ countTrue (baseAssign w.n' w.G' w.C')
      ((cpairs w.n' w.r₀).map fun (u, v) => cLit w.n' u v) := by
  let σ := baseAssign w.n' w.G' w.C'
  let psT := (cpairs w.n' w.r₀).filter fun p => evalLit σ (cLit w.n' p.1 p.2)
  have hcnt : countTrue σ ((cpairs w.n' w.r₀).map fun (u, v) => cLit w.n' u v) = psT.length := by
    unfold countTrue
    rw [List.filter_map, List.length_map]
    rfl
  rw [hcnt]
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let toEdge : ℕ × ℕ → Sym2 (Fin w.n') := fun p =>
    if h : p.1 < w.n' ∧ p.2 < w.n' then s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩)
    else s(⟨0, h0_lt⟩, ⟨0, h0_lt⟩)
  have hsub : w.C' ⊆ psT.toFinset.image toEdge := by
    intro e heC
    obtain ⟨x, y, rfl⟩ := sym2_exists_pair e
    have hadj : w.G'.Adj x y := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ heC)
    have hne : x.1 ≠ y.1 := fun h => w.G'.ne_of_adj hadj (Fin.ext h)
    rcases w.hall_meet_R₀ s(x, y) heC with ⟨z, hz, hz_lt⟩
    simp only [Sym2.mem_iff] at hz
    have hmin_lt : min x.1 y.1 < w.r₀ := by
      rcases hz with rfl | rfl <;> omega
    have hlt_or : x.1 < y.1 ∨ y.1 < x.1 := by omega
    rcases hlt_or with hxy | hyx
    · have hp : (x.1, y.1) ∈ psT := by
        refine List.mem_filter.mpr ⟨mem_cpairs_iff.mpr ⟨by omega, hxy, y.2⟩, ?_⟩
        rw [evalLit_cLit_baseAssign w.G' w.C' x.2 y.2]
        simp [heC]
      refine Finset.mem_image.mpr ⟨(x.1, y.1), List.mem_toFinset.mpr hp, ?_⟩
      simp [toEdge, x.2, y.2]
    · have hp : (y.1, x.1) ∈ psT := by
        refine List.mem_filter.mpr ⟨mem_cpairs_iff.mpr ⟨by omega, hyx, x.2⟩, ?_⟩
        rw [evalLit_cLit_baseAssign w.G' w.C' y.2 x.2]
        rw [Sym2.eq_swap]
        simp [heC]
      refine Finset.mem_image.mpr ⟨(y.1, x.1), List.mem_toFinset.mpr hp, ?_⟩
      simp [toEdge, x.2, y.2, Sym2.eq_swap]
  calc T ≤ w.C'.card := w.hclique.card_ge
    _ ≤ (psT.toFinset.image toEdge).card := Finset.card_le_card hsub
    _ ≤ psT.toFinset.card := Finset.card_image_le
    _ ≤ psT.length := List.toFinset_card_le psT

/-- Base-agreement version of `sorted_witness_sat_cnfGen`: returns an assignment `σ`
    agreeing with `baseAssign w.n' w.G' w.C'` on all `< baseTop w.n'`. -/
theorem sorted_witness_sat_cnfGen_base {Δ T : ℕ} (w : SortedWitness Δ T) :
    ∃ σ : ℕ → Bool,
      (∀ v < baseTop w.n', σ v = baseAssign w.n' w.G' w.C' v) ∧
      evalCNF σ (cnfGen w.n' w.r₀ Δ T).1 = true := by
  let σ₀ := baseAssign w.n' w.G' w.C'
  let degBlocks : List (ℕ → CNF × ℕ) :=
    (List.range w.n').map fun u => fun top => atMostSeq (degLits w.n' w.r₀ u) Δ top
  let cliqueBlock : ℕ → CNF × ℕ :=
    fun top => atLeastSeq ((cpairs w.n' w.r₀).map fun (u, v) => cLit w.n' u v) T top
  let sb2Blocks : List (ℕ → CNF × ℕ) :=
    (List.range (w.n' - w.r₀ - 1)).map fun o => fun top =>
      let xs := (List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o)
      let ys := (List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o + 1)
      lexGeEnc xs ys top
  have hchain := chainBlocks_sound
    (blocks := degBlocks ++ [cliqueBlock] ++ sb2Blocks)
    (base0 := baseTop w.n') (top := baseTop w.n') (σ₀ := σ₀) le_rfl (by
      intro b hb t ht
      have ht1 : 1 ≤ t := by unfold baseTop at ht; omega
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with (hb | rfl) | hb
      · rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
        have hu' : u < w.n' := List.mem_range.mp hu
        have hvalid := degLits_valid (r₀ := w.r₀) hu'
        refine ⟨atMostSeq_base_le _ _ _,
          atMostSeq_valid ht1 (fun l hl => (hvalid l hl).mono ht), ?_⟩
        intro σ hσ
        have hcnt : countTrue σ (degLits w.n' w.r₀ u) ≤ Δ := by
          rw [countTrue_congr hvalid hσ]
          exact countTrue_degLits_le w hu'
        exact atMostSeq_sound ht1 (fun l hl => (hvalid l hl).mono ht) hcnt
      · have hvalid := cpairs_cLit_valid w.hr₀_le_n'
        refine ⟨atLeastSeq_base_le _ _ _,
          atLeastSeq_valid ht1 (fun l hl => (hvalid l hl).mono ht), ?_⟩
        intro σ hσ
        have hcnt : T ≤ countTrue σ ((cpairs w.n' w.r₀).map fun (u, v) => cLit w.n' u v) := by
          rw [countTrue_congr hvalid hσ]
          exact countTrue_cpairs_ge w
        exact atLeastSeq_sound ht1 (fun l hl => (hvalid l hl).mono ht) hcnt
      · rcases List.mem_map.mp hb with ⟨o, ho, rfl⟩
        have ho' : o < w.n' - w.r₀ - 1 := List.mem_range.mp ho
        have hxs_val : ∀ l ∈ (List.range (w.r₀ - 2)).map (fun s => eLit w.n' (2 + s) (w.r₀ + o)),
            ValidLit (baseTop w.n') l := by
          intro l hl
          rcases List.mem_map.mp hl with ⟨s, hs, rfl⟩
          have hs' : s < w.r₀ - 2 := List.mem_range.mp hs
          exact eLit_valid (by have := w.hr₀_le_n'; omega) (by omega)
        have hys_val : ∀ l ∈ (List.range (w.r₀ - 2)).map (fun s => eLit w.n' (2 + s) (w.r₀ + o + 1)),
            ValidLit (baseTop w.n') l := by
          intro l hl
          rcases List.mem_map.mp hl with ⟨s, hs, rfl⟩
          have hs' : s < w.r₀ - 2 := List.mem_range.mp hs
          exact eLit_valid (by have := w.hr₀_le_n'; omega) (by omega)
        refine ⟨lexGeEnc_base_le _ _ _,
          lexGeEnc_valid ht1 (by simp)
            (fun l hl => (hxs_val l hl).mono ht)
            (fun l hl => (hys_val l hl).mono ht), ?_⟩
        intro σ hσ
        have hmx :
            (((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o)).map (evalLit σ)) =
            ((List.range (w.r₀ - 2)).map fun s =>
              if hs : 2 + s < w.n' then decide (w.G'.Adj ⟨2 + s, hs⟩ ⟨w.r₀ + o, by omega⟩) else false) := by
          rw [List.map_map]
          refine List.map_congr_left fun s hs => ?_
          have hs' : s < w.r₀ - 2 := List.mem_range.mp hs
          have h2lt : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
          simp only [Function.comp_apply, dif_pos h2lt]
          rw [evalLit_congr (hσ _ (eLit_valid h2lt (by omega)).2),
              evalLit_eLit_baseAssign w.G' w.C' h2lt (by omega)]
        have hmy :
            (((List.range (w.r₀ - 2)).map fun s => eLit w.n' (2 + s) (w.r₀ + o + 1)).map (evalLit σ)) =
            ((List.range (w.r₀ - 2)).map fun s =>
              if hs : 2 + s < w.n' then decide (w.G'.Adj ⟨2 + s, hs⟩ ⟨w.r₀ + o + 1, by omega⟩) else false) := by
          rw [List.map_map]
          refine List.map_congr_left fun s hs => ?_
          have hs' : s < w.r₀ - 2 := List.mem_range.mp hs
          have h2lt : 2 + s < w.n' := by have := w.hr₀_le_n'; omega
          simp only [Function.comp_apply, dif_pos h2lt]
          rw [evalLit_congr (hσ _ (eLit_valid h2lt (by omega)).2),
              evalLit_eLit_baseAssign w.G' w.C' h2lt (by omega)]
        have hlex := w.hSB2 o (by omega)
        rw [← hmx, ← hmy] at hlex
        exact lexGeEnc_sound ht1 (by simp)
          (fun l hl => (hxs_val l hl).mono ht)
          (fun l hl => (hys_val l hl).mono ht) hlex)
  obtain ⟨_, _, σ, hagree, haux_sat⟩ := hchain
  refine ⟨σ, hagree, ?_⟩
  unfold cnfGen
  dsimp only
  rw [evalCNF_append]
  have hcore_sat : evalCNF σ (coreClauses w.n' w.r₀) = true := by
    rw [evalCNF_congr_lt (coreClauses_valid w.hr₀_ge w.hr₀_le_n') hagree]
    exact coreClauses_sound w
  rw [hcore_sat, haux_sat]
  rfl

/-- **Main Soundness Theorem (general `Δ, T`)**:
    Any `SortedWitness Δ T` satisfies `(cnfGen w.n' w.r₀ Δ T).1`. -/
theorem sorted_witness_sat_cnfGen {Δ T : ℕ} (w : SortedWitness Δ T) :
    ∃ σ : ℕ → Bool, evalCNF σ (cnfGen w.n' w.r₀ Δ T).1 = true :=
  let ⟨σ, _, hs⟩ := sorted_witness_sat_cnfGen_base w
  ⟨σ, hs⟩

/-! ### Part 4: Final Theorems for `Δ = 5, T = 30` -/

/-- **Main Reduction-to-SAT Theorem (`Δ = 5, T = 30`)**:
    Every finite simple graph `G` on `Fin N` with maximum degree `≤ 5` containing a strong clique
    `C` of size `≥ 30` gives rise to some `(n, r₀) ∈ cases5` (one of the 78 explicit cases)
    and an assignment `σ : ℕ → Bool` satisfying `evalCNF σ (cnf n r₀) = true`. -/
theorem strong_clique_5_30_implies_cases5_sat {N : ℕ}
    (G : SimpleGraph (Fin N)) (hΔ : MaxDegreeLe G 5)
    (C : Finset (Sym2 (Fin N))) (hC : IsStrongClique G C 30) :
    ∃ p ∈ cases5, ∃ σ : ℕ → Bool, evalCNF σ (cnf p.1 p.2) = true := by
  obtain ⟨w⟩ := strong_clique_reduction (by decide : 1 ≤ 30) G hΔ C hC
  obtain ⟨sw⟩ := sort_reduced_witness w
  obtain ⟨σ, hsat⟩ := sorted_witness_sat_cnfGen sw
  have hbounds := reduced_bounds_5_30 sw.toReducedWitness
  have hmem : (sw.n', sw.r₀) ∈ cases5 := (mem_cases5_iff sw.n' sw.r₀).mpr hbounds
  exact ⟨(sw.n', sw.r₀), hmem, σ, hsat⟩

/-- **Final Conditional Strong-Clique Theorem (`Δ ≤ 5 ⇒ |C| ≤ 29`)**:
    Stated honestly conditional on the 78 external UNSAT facts for `cnf p.1 p.2` (`p ∈ cases5`),
    which are verified externally by `cake_lpr` on the DIMACS files emitted from `cnf`.
    No custom axioms, no `native_decide`, no `sorry`. -/
theorem strong_clique_bound_deg5_conditional
    (hUnsat : ∀ p ∈ cases5, ∀ σ : ℕ → Bool, evalCNF σ (cnf p.1 p.2) = false)
    {N : ℕ} (G : SimpleGraph (Fin N)) (hΔ : MaxDegreeLe G 5)
    (C : Finset (Sym2 (Fin N)))
    (hsub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hpair : ∀ e₁ ∈ C, ∀ e₂ ∈ C, StrongAdj G e₁ e₂) :
    C.card ≤ 29 := by
  by_contra hgt
  have hge30 : 30 ≤ C.card := by omega
  have hC : IsStrongClique G C 30 := ⟨hge30, hsub, hpair⟩
  obtain ⟨p, hp, σ, hsat⟩ := strong_clique_5_30_implies_cases5_sat G hΔ C hC
  have hfalse := hUnsat p hp σ
  rw [hsat] at hfalse
  exact Bool.noConfusion hfalse

#print axioms strong_clique_5_30_implies_cases5_sat
#print axioms strong_clique_bound_deg5_conditional
#print axioms cnf_valid

end Erdos149

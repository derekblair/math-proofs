import MathProofs.Sheehan.PortCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Exponentially Many Hamilton Cycles Defeating Thomassen's Weak-Domination Criterion

This module gives an end-to-end `SimpleGraph V` formalization of `MANY-HAMILTON-WEAK-OBSTRUCTIONS.md`,
proving unconditionally that for every `k ≥ 1` there is a single finite simple 4-regular graph
`weakObsGraph k` of order `40 * k` possessing `7 ^ k` pairwise distinct Hamilton cycles, EVERY ONE
of which fails Thomassen's weak blue-domination premise:

1. **Weak blue-domination (`IsWeakBlueDomSet`)** and the **abstract port-packing obstruction
   theorem (`port_packing_no_weak_dom`)**: on ANY simple skeleton `Skel` with 4-port blocks joined
   along a port seam and a distance-3 packing `Mod` of modified blocks (ordinary blocks require
   `≥ 3` selected ports on any nonempty local weak state; modified blocks require `≥ 1`), NO
   nonempty global weak blue-dominating `R`-independent set exists (`2k ≤ k → k = 0`).
2. **Kernel-verified 8-vertex block & 7 distinct replacement covers**: all 7 covers on `Fin 8`
   (preserving endpoint pairs `(0, 1)` and `(2, 7)` inside the fixed 14-edge local graph) are
   verified by kernel `decide` to have distinct red edge sets, valid 2-path spanning covers,
   exact local degree 3 at ports `{0, 1, 2, 7}` and 4 at interior vertices `{3, 4, 5, 6}`, exact
   complementary blue degree 2 everywhere, `≥ 3` selected ports on all nonempty weak states for
   cover `0`, and `≥ 1` selected port on all nonempty weak states for all 7 covers `0..6`.
3. **Explicit optimal-density family `weakObsGraph k` on `Fin (5 * k) × Fin 8` (`k ≥ 1`)**:
   lifted from the squared cycle `C_{5k}^2` with distance-3 packing `{0, 5, ..., 5(k-1)}` (density
   `1/5`) and an explicit single-Euler-circuit seam wiring (handling both odd and even `k`),
   producing `7 ^ k` provably distinct Hamilton cycles of the exact same simple 4-regular graph
   of order `40 * k`, every one admitting NO nonempty weakly blue-dominating `R`-independent set
   (`exists_exp_weak_dom_obstructions`).
-/

open Finset

namespace Sheehan

namespace WeakDomination

/-! ### Section 1: Weak Blue-Domination and Abstract Port-Packing Obstruction Lemma -/

section PortPacking

variable {V M B : Type*} [DecidableEq V] [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]

/-- Thomassen's weak blue-domination premise on a simple graph `G` with red Hamilton cycle `R`:
`S` is a nonempty `R`-independent set such that every `R`-neighbor `v` of a vertex `u ∈ S` has a
blue (`G \ R`) neighbor `w ∈ S`. -/
def IsWeakBlueDomSet (G : SimpleGraph V) (R : Finset (Sym2 V)) (S : Finset V) : Prop :=
  S.Nonempty ∧
  (∀ u ∈ S, ∀ v ∈ S, s(u, v) ∉ R) ∧
  (∀ u ∈ S, ∀ v : V, s(u, v) ∈ R → ∃ w ∈ S, G.Adj v w ∧ s(v, w) ∉ R)

/-- **Abstract Port-Packing Obstruction Theorem**:
Let `G` be a simple graph on `M × B` whose blocks are joined by red seam edges along a simple
skeleton `Skel` on `M` via a 4-port set `ports : Finset B` and an involution `seam` sending each
block's 4 ports to 4 distinct `Skel`-neighbors, with all blue edges (`G \ R`) internal to blocks.
If `Mod ⊆ M` is a distance-3 packing in `Skel` (no two vertices in `Mod` are adjacent or share a
common neighbor outside `Mod`), and every nonempty local weak slice selects `≥ 3` ports in an
ordinary block (`m ∉ Mod`) and `≥ 1` port in a modified block (`m ∈ Mod`), then `G` admits NO
nonempty weakly blue-dominating `R`-independent set. -/
theorem port_packing_no_weak_dom
    (Skel : SimpleGraph M) (ports : Finset B) (hports4 : ports.card = 4)
    (G : SimpleGraph (M × B)) (R : Finset (Sym2 (M × B)))
    (Mod : Finset M)
    (hMod_indep : ∀ m₁ ∈ Mod, ∀ m₂ ∈ Mod, m₁ ≠ m₂ → ¬ Skel.Adj m₁ m₂)
    (hMod_dist3 : ∀ m ∉ Mod, ∀ m₁ ∈ Mod, ∀ m₂ ∈ Mod,
      Skel.Adj m m₁ → Skel.Adj m m₂ → m₁ = m₂)
    (seam : M × B → M × B)
    (hseam_port : ∀ m, ∀ p ∈ ports, (seam (m, p)).2 ∈ ports)
    (hseam_invol : ∀ m, ∀ p ∈ ports, seam (seam (m, p)) = (m, p))
    (hseam_skel : ∀ m, ∀ p ∈ ports, Skel.Adj m (seam (m, p)).1)
    (hseam_red : ∀ m, ∀ p ∈ ports, s((m, p), seam (m, p)) ∈ R)
    (hseam_dist_nbr : ∀ m, ∀ p₁ ∈ ports, ∀ p₂ ∈ ports,
      (seam (m, p₁)).1 = (seam (m, p₂)).1 → p₁ = p₂)
    (hblue_internal : ∀ x y : M × B, G.Adj x y → s(x, y) ∉ R → x.1 = y.1)
    (hord_three : ∀ S : Finset (M × B), IsWeakBlueDomSet G R S →
      ∀ m ∉ Mod, (∃ b : B, (m, b) ∈ S) → 3 ≤ (ports.filter fun p => (m, p) ∈ S).card)
    (hmod_one : ∀ S : Finset (M × B), IsWeakBlueDomSet G R S →
      ∀ m ∈ Mod, (∃ b : B, (m, b) ∈ S) → 1 ≤ (ports.filter fun p => (m, p) ∈ S).card) :
    ∀ S : Finset (M × B), ¬ IsWeakBlueDomSet G R S := by
  classical
  intro S hS
  let OrdNE : Finset M := univ.filter fun m => m ∉ Mod ∧ ∃ b : B, (m, b) ∈ S
  let SelOrd : Finset (M × B) := (OrdNE ×ˢ ports).filter fun x => x ∈ S
  let ToMod : Finset (M × B) := SelOrd.filter fun x => (seam x).1 ∈ Mod
  let ToOrd : Finset (M × B) := SelOrd.filter fun x => (seam x).1 ∉ Mod
  let FreeOrd : Finset (M × B) := (OrdNE ×ˢ ports).filter fun x => x ∉ S
  -- Step 1: `3 * OrdNE.card ≤ SelOrd.card`.
  have hSel_card : SelOrd.card = ∑ m ∈ OrdNE, (ports.filter fun p => (m, p) ∈ S).card := by
    have hbi : SelOrd = OrdNE.biUnion fun m => (ports.filter fun p => (m, p) ∈ S).map
        ⟨fun p => (m, p), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨m, p⟩
      simp only [SelOrd, mem_filter, mem_product, mem_biUnion, mem_map]
      constructor
      · rintro ⟨⟨hm, hp⟩, hSmp⟩; exact ⟨m, hm, p, ⟨hp, hSmp⟩, rfl⟩
      · rintro ⟨m', hm', p', ⟨hp', hS'⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨⟨hm', hp'⟩, hS'⟩
    rw [hbi, card_biUnion]
    · refine sum_congr rfl fun m _ => card_map _
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases mem_map.mp hx2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hsum_le_nat : ∀ (U : Finset M) (f g : M → ℕ),
      (∀ m ∈ U, f m ≤ g m) → ∑ m ∈ U, f m ≤ ∑ m ∈ U, g m := by
    intro U f g hfg
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact Nat.add_le_add (hfg a (mem_insert_self a t))
        (ih fun m hm => hfg m (mem_insert_of_mem hm))
  have h3k : 3 * OrdNE.card ≤ SelOrd.card := by
    rw [hSel_card]
    calc 3 * OrdNE.card = ∑ _m ∈ OrdNE, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ m ∈ OrdNE, (ports.filter fun p => (m, p) ∈ S).card := by
        refine hsum_le_nat OrdNE _ _ fun m hm => ?_
        rcases (mem_filter.mp hm).2 with ⟨hnotM, hne⟩
        exact hord_three S hS m hnotM hne
  -- Step 2: `SelOrd.card = ToMod.card + ToOrd.card`.
  have hsplit : SelOrd.card = ToMod.card + ToOrd.card := by
    have hdisj : Disjoint ToMod ToOrd := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : ToMod ∪ ToOrd = SelOrd := by
      ext x; simp only [ToMod, ToOrd, mem_union, mem_filter]
      by_cases h : (seam x).1 ∈ Mod <;> simp [h]
    rw [← card_union_of_disjoint hdisj, hunion]
  -- Step 3: `ToMod.card ≤ OrdNE.card` (each ordinary block has at most 1 modified neighbor).
  have hToMod : ToMod.card ≤ OrdNE.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    · intro x hx y hy hfst
      rcases x with ⟨m₁, p₁⟩; rcases y with ⟨m₂, p₂⟩
      dsimp only at hfst; subst hfst
      have hx' := mem_filter.mp (Finset.mem_coe.mp hx)
      have hy' := mem_filter.mp (Finset.mem_coe.mp hy)
      have hxm := mem_product.mp (mem_filter.mp hx'.1).1
      have hym := mem_product.mp (mem_filter.mp hy'.1).1
      have hm_not : m₁ ∉ Mod := (mem_filter.mp hxm.1).2.1
      have h1 : Skel.Adj m₁ (seam (m₁, p₁)).1 := hseam_skel m₁ p₁ hxm.2
      have h2 : Skel.Adj m₁ (seam (m₁, p₂)).1 := hseam_skel m₁ p₂ hym.2
      have hnbr_eq : (seam (m₁, p₁)).1 = (seam (m₁, p₂)).1 :=
        hMod_dist3 m₁ hm_not _ hx'.2 _ hy'.2 h1 h2
      have hp_eq : p₁ = p₂ := hseam_dist_nbr m₁ p₁ hxm.2 p₂ hym.2 hnbr_eq
      rw [hp_eq]
  -- Step 4: `ToOrd.card ≤ FreeOrd.card ≤ OrdNE.card`.
  have hToOrd_le_Free : ToOrd.card ≤ FreeOrd.card := by
    refine Finset.card_le_card_of_injOn seam ?_ ?_
    · intro x hx
      rcases x with ⟨m, p⟩
      have hx' := mem_filter.mp hx
      have hxSel := mem_filter.mp hx'.1
      have hxp := mem_product.mp hxSel.1
      have hp : p ∈ ports := hxp.2
      have hxS : (m, p) ∈ S := hxSel.2
      have hnotS : seam (m, p) ∉ S := fun hyS =>
        hS.2.1 (m, p) hxS (seam (m, p)) hyS (hseam_red m p hp)
      obtain ⟨w, hwS, hadj, hnotR⟩ := hS.2.2 (m, p) hxS (seam (m, p)) (hseam_red m p hp)
      have hw1 : (seam (m, p)).1 = w.1 := hblue_internal (seam (m, p)) w hadj hnotR
      have hm'_ord : (seam (m, p)).1 ∈ OrdNE :=
        mem_filter.mpr ⟨mem_univ _, hx'.2, w.2, hw1 ▸ hwS⟩
      have hp' : (seam (m, p)).2 ∈ ports := hseam_port m p hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm'_ord, hp'⟩, hnotS⟩
    · intro x hx y hy hEq
      rcases x with ⟨m₁, p₁⟩; rcases y with ⟨m₂, p₂⟩
      have hp₁ : p₁ ∈ ports := (mem_product.mp (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hx)).1).1).2
      have hp₂ : p₂ ∈ ports := (mem_product.mp (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hy)).1).1).2
      have := congrArg seam hEq
      rwa [hseam_invol m₁ p₁ hp₁, hseam_invol m₂ p₂ hp₂] at this
  have hFree_le : FreeOrd.card ≤ OrdNE.card := by
    have hbi : FreeOrd = OrdNE.biUnion fun m => (ports.filter fun p => (m, p) ∉ S).map
        ⟨fun p => (m, p), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨m, p⟩
      simp only [FreeOrd, mem_filter, mem_product, mem_biUnion, mem_map]
      constructor
      · rintro ⟨⟨hm, hp⟩, hnot⟩; exact ⟨m, hm, p, ⟨hp, hnot⟩, rfl⟩
      · rintro ⟨m', hm', p', ⟨hp', hnot⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨⟨hm', hp'⟩, hnot⟩
    rw [hbi, card_biUnion]
    · calc ∑ m ∈ OrdNE, ((ports.filter fun p => (m, p) ∉ S).map _).card
          = ∑ m ∈ OrdNE, (ports.filter fun p => (m, p) ∉ S).card :=
            sum_congr rfl fun m _ => card_map _
        _ ≤ ∑ _m ∈ OrdNE, 1 := by
            refine hsum_le_nat OrdNE _ _ fun m hm => ?_
            rcases (mem_filter.mp hm).2 with ⟨hnotM, hne⟩
            have h3 := hord_three S hS m hnotM hne
            have hdisj_p : Disjoint (ports.filter fun p => (m, p) ∈ S) (ports.filter fun p => (m, p) ∉ S) :=
              Finset.disjoint_left.mpr fun p h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
            have hsum : (ports.filter fun p => (m, p) ∈ S).card +
                (ports.filter fun p => (m, p) ∉ S).card = ports.card := by
              rw [← card_union_of_disjoint hdisj_p]
              congr 1; ext p; simp only [mem_union, mem_filter]
              by_cases h : (m, p) ∈ S <;> simp [h]
            omega
        _ = OrdNE.card := by simp
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases mem_map.mp hx2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  -- Step 5: `3k ≤ 2k → k = 0`, so every selected vertex lies in `Mod`.
  have hOrd_empty : OrdNE = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    have h0 : OrdNE.card = 0 := by omega
    rw [Finset.card_eq_zero] at h0
    intro m hm; rw [h0] at hm; exact Finset.notMem_empty m hm
  -- Step 6: Any nonempty modified block selects a port whose seam partner lies in an ordinary block!
  obtain ⟨⟨m₀, b₀⟩, hmb₀⟩ := hS.1
  have hm₀_mod : m₀ ∈ Mod := by
    by_contra hnotM
    have hm₀_ord : m₀ ∈ OrdNE := mem_filter.mpr ⟨mem_univ _, hnotM, b₀, hmb₀⟩
    rw [hOrd_empty] at hm₀_ord; exact Finset.notMem_empty _ hm₀_ord
  have hport_pos : 0 < (ports.filter fun p => (m₀, p) ∈ S).card :=
    lt_of_lt_of_le (by omega) (hmod_one S hS m₀ hm₀_mod ⟨b₀, hmb₀⟩)
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hport_pos
  rcases mem_filter.mp hp₀ with ⟨hp₀_port, hp₀S⟩
  have hadj_skel : Skel.Adj m₀ (seam (m₀, p₀)).1 := hseam_skel m₀ p₀ hp₀_port
  have hm₁_notM : (seam (m₀, p₀)).1 ∉ Mod := fun hm₁M =>
    hMod_indep m₀ hm₀_mod _ hm₁M (Skel.ne_of_adj hadj_skel) hadj_skel
  obtain ⟨w, hwS, hadj_w, hnotR_w⟩ :=
    hS.2.2 (m₀, p₀) hp₀S (seam (m₀, p₀)) (hseam_red m₀ p₀ hp₀_port)
  have hw1 : (seam (m₀, p₀)).1 = w.1 := hblue_internal (seam (m₀, p₀)) w hadj_w hnotR_w
  have hm₁_ord : (seam (m₀, p₀)).1 ∈ OrdNE :=
    mem_filter.mpr ⟨mem_univ _, hm₁_notM, w.2, hw1 ▸ hwS⟩
  rw [hOrd_empty] at hm₁_ord
  exact Finset.notMem_empty _ hm₁_ord

end PortPacking

/-! ### Section 2: Kernel-Verified 8-Vertex Block and Seven Replacement Covers -/

/-- The 4 port indices `{0, 1, 2, 7}` of the 8-vertex block. -/
def blockPorts : Finset (Fin 8) := {0, 1, 2, 7}

lemma card_blockPorts : blockPorts.card = 4 := by decide

/-- Boolean test for membership in `{0, 1, 2, 7}`. -/
def isBlockPort (b : Fin 8) : Bool :=
  b == 0 || b == 1 || b == 2 || b == 7

lemma mem_blockPorts_iff (b : Fin 8) : b ∈ blockPorts ↔ isBlockPort b = true := by
  fin_cases b <;> decide

/-- Explicit list of the 14 undirected edges of the fixed 8-vertex local block. -/
def localBlockEdges : List (Fin 8 × Fin 8) :=
  [(0,1),(2,3),(3,4),(4,5),(5,6),(6,7),(0,3),(1,3),(1,5),(0,5),(2,6),(4,6),(4,7),(2,7)]

/-- Symmetric adjacency predicate for the 8-vertex local block. -/
def localAdjBool (a b : Fin 8) : Bool :=
  localBlockEdges.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

/-- First spanning red path (from `0` to `1`) for each of the 7 replacement covers. -/
def variantPath1 : Fin 7 → List (Fin 8)
  | ⟨0, _⟩ => [0, 1]
  | ⟨1, _⟩ => [0, 3, 4, 5, 1]
  | ⟨2, _⟩ => [0, 3, 4, 6, 5, 1]
  | ⟨3, _⟩ => [0, 3, 1]
  | ⟨4, _⟩ => [0, 5, 4, 3, 1]
  | ⟨5, _⟩ => [0, 5, 6, 4, 3, 1]
  | ⟨6, _⟩ => [0, 5, 1]

/-- Second spanning red path (from `2` to `7`) for each of the 7 replacement covers. -/
def variantPath2 : Fin 7 → List (Fin 8)
  | ⟨0, _⟩ => [2, 3, 4, 5, 6, 7]
  | ⟨1, _⟩ => [2, 6, 7]
  | ⟨2, _⟩ => [2, 7]
  | ⟨3, _⟩ => [2, 6, 5, 4, 7]
  | ⟨4, _⟩ => [2, 6, 7]
  | ⟨5, _⟩ => [2, 7]
  | ⟨6, _⟩ => [2, 3, 4, 6, 7]

/-- Consecutive pairs along a vertex list. -/
def listPairs : List (Fin 8) → List (Fin 8 × Fin 8)
  | a :: b :: xs => (a, b) :: listPairs (b :: xs)
  | _ => []

/-- The 6 internal red edges of replacement cover `v : Fin 7`. -/
def variantRedEdges (v : Fin 7) : List (Fin 8 × Fin 8) :=
  listPairs (variantPath1 v) ++ listPairs (variantPath2 v)

/-- Symmetric red adjacency inside the 8-vertex block for cover `v : Fin 7`. -/
def variantRedBool (v : Fin 7) (a b : Fin 8) : Bool :=
  (variantRedEdges v).any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

/-- Complementary internal blue edges (the 8 local block edges not used by cover `v`). -/
def variantBlueEdges (v : Fin 7) : List (Fin 8 × Fin 8) :=
  localBlockEdges.filter fun e => !variantRedBool v e.1 e.2

/-- Symmetric internal blue adjacency for cover `v : Fin 7`. -/
def variantBlueBool (v : Fin 7) (a b : Fin 8) : Bool :=
  localAdjBool a b && !variantRedBool v a b

lemma localAdjBool_symm : ∀ a b : Fin 8, localAdjBool a b = localAdjBool b a := by decide
lemma localAdjBool_irrefl : ∀ a : Fin 8, localAdjBool a a = false := by decide
lemma variantRedBool_symm : ∀ v : Fin 7, ∀ a b : Fin 8, variantRedBool v a b = variantRedBool v b a := by decide
lemma variantRedBool_irrefl : ∀ v : Fin 7, ∀ a : Fin 8, variantRedBool v a a = false := by decide
lemma variantRedBool_sub_local : ∀ v : Fin 7, ∀ a b : Fin 8,
    variantRedBool v a b = true → localAdjBool a b = true := by decide

/-- All 7 replacement covers have pairwise distinct internal red edge sets. -/
theorem variantRedBool_injective : ∀ v₁ v₂ : Fin 7,
    (∀ a b : Fin 8, variantRedBool v₁ a b = variantRedBool v₂ a b) → v₁ = v₂ := by decide

/-- Local block degree is 3 at every port `{0, 1, 2, 7}` and 4 at every interior vertex `{3, 4, 5, 6}`. -/
lemma localAdjBool_deg : ∀ x : Fin 8,
    (univ.filter fun y : Fin 8 => localAdjBool x y = true).card = if isBlockPort x then 3 else 4 := by
  decide

/-- Internal red degree of every variant is 1 at ports and 2 at interior vertices. -/
lemma variantRedBool_deg : ∀ v : Fin 7, ∀ x : Fin 8,
    (univ.filter fun y : Fin 8 => variantRedBool v x y = true).card = if isBlockPort x then 1 else 2 := by
  decide

/-- Internal complementary blue degree of every variant is 2 at every vertex of `Fin 8`. -/
lemma variantBlueBool_deg : ∀ v : Fin 7, ∀ x : Fin 8,
    (univ.filter fun y : Fin 8 => variantBlueBool v x y = true).card = 2 := by
  decide

/-- Every vertex of `Fin 8` appears on `variantPath1 v` (linking `0` to `1`) or `variantPath2 v`
(linking `2` to `7`), with every consecutive step a valid red edge of `v`. -/
lemma variantPaths_endpoints_and_cover : ∀ v : Fin 7,
    (variantPath1 v).head? = some 0 ∧ (variantPath1 v).getLast? = some 1 ∧
    (variantPath2 v).head? = some 2 ∧ (variantPath2 v).getLast? = some 7 ∧
    (∀ x : Fin 8, x ∈ variantPath1 v ∨ x ∈ variantPath2 v) := by
  decide

/-- Consecutive elements of `variantPath1 v` are red-adjacent in `v`. -/
lemma listPairs_sub_variantRed1 (v : Fin 7) :
    ∀ e ∈ listPairs (variantPath1 v), variantRedBool v e.1 e.2 = true := by
  revert v; decide

/-- Consecutive elements of `variantPath2 v` are red-adjacent in `v`. -/
lemma listPairs_sub_variantRed2 (v : Fin 7) :
    ∀ e ∈ listPairs (variantPath2 v), variantRedBool v e.1 e.2 = true := by
  revert v; decide

/-- Lift any `List (Fin 8)` whose consecutive pairs are adjacent in a graph `H` to reachability
from its head to every element of the list (including its last element). -/
lemma reachable_of_listPairs {α : Type*} (H : SimpleGraph α) (ι : Fin 8 → α) :
    ∀ (l : List (Fin 8)),
      (∀ e ∈ listPairs l, H.Adj (ι e.1) (ι e.2)) →
      ∀ a, l.head? = some a → ∀ b ∈ l, H.Reachable (ι a) (ι b)
  | [], _, _, hhead, _, _ => nomatch hhead
  | [x], _, a, hhead, b, hb => by
    have ha : x = a := Option.some.inj hhead
    have hbx : b = x := List.mem_singleton.mp hb
    subst ha; subst hbx; exact .refl _
  | x :: y :: xs, hadj, a, hhead, b, hb => by
    have ha : x = a := Option.some.inj hhead
    subst ha
    have hxy : H.Adj (ι x) (ι y) := hadj (x, y) (List.mem_cons_self ..)
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact .refl _
    · have ih := reachable_of_listPairs H ι (y :: xs)
        (fun e he => hadj e (List.mem_cons_of_mem _ he)) y rfl b hb'
      exact hxy.reachable.trans ih

/-- Boolean function on `Fin 8` from 8 explicit Booleans (depth-8 kernel-decidable enumeration). -/
def bool8Fun (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 8 → Bool
  | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5 | ⟨6, _⟩ => b6 | ⟨7, _⟩ => b7

/-- Fast check for an internal local weak blue-dominating `R`-independent state of cover `v`. -/
def localWeakFun (v : Fin 7) (f : Fin 8 → Bool) : Bool :=
  let blueDom (x : Fin 8) : Bool :=
    (variantBlueEdges v).any fun e => (e.1 == x && f e.2) || (e.2 == x && f e.1)
  (variantRedEdges v).all fun e =>
    (!f e.1 || (!f e.2 && blueDom e.2)) && (!f e.2 || (!f e.1 && blueDom e.1))

/-- Nonemptiness test on 8 Booleans. -/
def bool8Nonempty (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  b0 || b1 || b2 || b3 || b4 || b5 || b6 || b7

/-- Number of selected ports `{0, 1, 2, 7}`. -/
def bool8PortCount (b0 b1 b2 b7 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b7 then 1 else 0)

/-- Kernel-verified ordinary-block property: every nonempty local weak state of cover `0` selects
at least 3 (in fact, exactly 3) of the 4 ports `{0, 1, 2, 7}`. -/
theorem ordinary_bool8_three_ports :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      bool8Nonempty b0 b1 b2 b3 b4 b5 b6 b7 = true →
      localWeakFun 0 (bool8Fun b0 b1 b2 b3 b4 b5 b6 b7) = true →
      3 ≤ bool8PortCount b0 b1 b2 b7 := by
  decide

/-- Kernel-verified modified-block property: for EVERY replacement cover `v : Fin 7`, every
nonempty local weak state selects at least 1 of the 4 ports `{0, 1, 2, 7}`. -/
theorem modified_bool8_one_port :
    ∀ v : Fin 7, ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      bool8Nonempty b0 b1 b2 b3 b4 b5 b6 b7 = true →
      localWeakFun v (bool8Fun b0 b1 b2 b3 b4 b5 b6 b7) = true →
      1 ≤ bool8PortCount b0 b1 b2 b7 := by
  decide

/-- Helper verifying equivalence of `variantBlueEdges v` membership and `variantBlueBool v`. -/
private lemma variantBlueEdges_iff : ∀ v : Fin 7, ∀ a b : Fin 8,
    variantBlueBool v a b = true ↔
      (variantBlueEdges v).any (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)) = true := by
  decide

lemma bool8Fun_eq (f : Fin 8 → Bool) :
    bool8Fun (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) = f := by
  funext x; fin_cases x <;> rfl

lemma bool8Nonempty_of_true (f : Fin 8 → Bool) (x : Fin 8) (hx : f x = true) :
    bool8Nonempty (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) = true := by
  unfold bool8Nonempty
  match x with
  | ⟨0, _⟩ => change f 0 = true at hx; simp [hx]
  | ⟨1, _⟩ => change f 1 = true at hx; simp [hx]
  | ⟨2, _⟩ => change f 2 = true at hx; simp [hx]
  | ⟨3, _⟩ => change f 3 = true at hx; simp [hx]
  | ⟨4, _⟩ => change f 4 = true at hx; simp [hx]
  | ⟨5, _⟩ => change f 5 = true at hx; simp [hx]
  | ⟨6, _⟩ => change f 6 = true at hx; simp [hx]
  | ⟨7, _⟩ => change f 7 = true at hx; simp [hx]

lemma bool8PortCount_eq_card (A : Finset (Fin 8)) :
    bool8PortCount (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (2 ∈ A)) (decide (7 ∈ A)) =
      (blockPorts.filter fun p => p ∈ A).card := by
  unfold bool8PortCount blockPorts
  simp only [decide_eq_true_eq]
  rw [filter_insert, filter_insert, filter_insert, filter_singleton]
  have h01 : (0 : Fin 8) ∉ ({1, 2, 7} : Finset (Fin 8)) := by decide
  have h12 : (1 : Fin 8) ∉ ({2, 7} : Finset (Fin 8)) := by decide
  have h27 : (2 : Fin 8) ∉ ({7} : Finset (Fin 8)) := by decide
  split_ifs <;> simp_all [card_insert_of_notMem]

/-- Bridge from a `Finset (Fin 8)` local weak slice to `localWeakFun v (fun x => decide (x ∈ A)) = true`. -/
lemma localWeakFun_of_local_prop (v : Fin 7) (A : Finset (Fin 8))
    (hind : ∀ a ∈ A, ∀ b ∈ A, variantRedBool v a b = false)
    (hdom : ∀ a ∈ A, ∀ b : Fin 8, variantRedBool v a b = true →
      ∃ c ∈ A, variantBlueBool v b c = true) :
    localWeakFun v (fun x => decide (x ∈ A)) = true := by
  unfold localWeakFun
  rw [List.all_eq_true]
  intro e he
  have hred : variantRedBool v e.1 e.2 = true := by
    unfold variantRedBool; rw [List.any_eq_true]
    exact ⟨e, he, by simp⟩
  have hred_symm : variantRedBool v e.2 e.1 = true := by
    rw [variantRedBool_symm]; exact hred
  have hblue_ok : ∀ x : Fin 8, (∃ c ∈ A, variantBlueBool v x c = true) →
      ((variantBlueEdges v).any fun e' =>
        (e'.1 == x && decide (e'.2 ∈ A)) || (e'.2 == x && decide (e'.1 ∈ A))) = true := by
    intro x ⟨c, hcA, hbc⟩
    have hbe := (variantBlueEdges_iff v x c).mp hbc
    rw [List.any_eq_true] at hbe ⊢
    rcases hbe with ⟨e', he'B, he'eq⟩
    refine ⟨e', he'B, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he'eq ⊢
    rcases he'eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, hcA⟩
    · exact Or.inr ⟨rfl, hcA⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · by_cases h1 : e.1 ∈ A
    · right
      have h2not : e.2 ∉ A := fun h2 => by have := hind e.1 h1 e.2 h2; rw [hred] at this; exact Bool.noConfusion this
      exact ⟨h2not, hblue_ok e.2 (hdom e.1 h1 e.2 hred)⟩
    · exact Or.inl h1
  · by_cases h2 : e.2 ∈ A
    · right
      have h1not : e.1 ∉ A := fun h1 => by have := hind e.2 h2 e.1 h1; rw [hred_symm] at this; exact Bool.noConfusion this
      exact ⟨h1not, hblue_ok e.1 (hdom e.2 h2 e.1 hred_symm)⟩
    · exact Or.inl h2

/-! ### Section 3: Explicit Optimal-Density Infinite Family `weakObsGraph k` (`40 * k` Vertices) -/

section OptimalDensityFamily

/-- The squared cycle `C_{5k}^2` on `Fin (5 * k)` (`k ≥ 1`, so `5 * k ≥ 5`). -/
def skelGraph (k : ℕ) (hk : 1 ≤ k) : SimpleGraph (Fin (5 * k)) where
  Adj i j :=
    letI : NeZero (5 * k) := ⟨by omega⟩
    j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2
  symm := ⟨fun i j h => by
    let : NeZero (5 * k) := ⟨by omega⟩
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (by abel))
    · exact Or.inl (by abel)
    · exact Or.inr (Or.inr (Or.inr (by abel)))
    · exact Or.inr (Or.inr (Or.inl (by abel)))⟩
  loopless := ⟨fun i h => by
    let : NeZero (5 * k) := ⟨by omega⟩
    have h1v : (1 : Fin (5 * k)).val = 1 := by
      change 1 % (5 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
    have h2v : (2 : Fin (5 * k)).val = 2 := by
      change 2 % (5 * k) = 2; exact Nat.mod_eq_of_lt (by omega)
    rcases h with h1 | h1 | h2 | h2
    · have : (1 : Fin (5 * k)) = 0 := by
        have := congrArg (· - i) h1; simpa using this.symm
      have := congrArg Fin.val this; rw [h1v, Fin.val_zero] at this; omega
    · have : (1 : Fin (5 * k)) = 0 := by
        have := congrArg (fun x => i - x) h1; simpa using this.symm
      have := congrArg Fin.val this; rw [h1v, Fin.val_zero] at this; omega
    · have : (2 : Fin (5 * k)) = 0 := by
        have := congrArg (· - i) h2; simpa using this.symm
      have := congrArg Fin.val this; rw [h2v, Fin.val_zero] at this; omega
    · have : (2 : Fin (5 * k)) = 0 := by
        have := congrArg (fun x => i - x) h2; simpa using this.symm
      have := congrArg Fin.val this; rw [h2v, Fin.val_zero] at this; omega⟩

/-- Optimal-density (`1/5`) distance-3 packing `{0, 5, 10, ..., 5(k-1)}` in `C_{5k}^2`. -/
def modPacking (k : ℕ) : Finset (Fin (5 * k)) :=
  univ.filter fun i => i.1 % 5 = 0

lemma card_modPacking (k : ℕ) : (modPacking k).card = k := by
  have hbij : (modPacking k).card = (univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun i _ => ⟨i.1 / 5, by have := i.isLt; omega⟩) ?_ ?_ ?_
    · intro i _; exact mem_univ _
    · intro a ha b hb hEq
      have ha5 : a.1 % 5 = 0 := (mem_filter.mp ha).2
      have hb5 : b.1 % 5 = 0 := (mem_filter.mp hb).2
      have hdiv : a.1 / 5 = b.1 / 5 := congrArg Fin.val hEq
      exact Fin.ext (by omega)
    · intro t _
      refine ⟨⟨5 * t.1, by have := t.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, ?_⟩
      ext; dsimp only; omega
  rw [hbij, card_univ, Fintype.card_fin]

/-- Helper: in `Fin (5 * k)` (`k ≥ 1`), `d = a - b` having `5 ∣ a.1` and `5 ∣ b.1` implies `5 ∣ d.1`. -/
private lemma sub_mod5_zero {k : ℕ} (hk : 1 ≤ k) {a b : Fin (5 * k)}
    (ha : a.1 % 5 = 0) (hb : b.1 % 5 = 0) :
    let : NeZero (5 * k) := ⟨by omega⟩
    (a - b).1 % 5 = 0 := by
  let : NeZero (5 * k) := ⟨by omega⟩
  have ha_lt := a.isLt; have hb_lt := b.isLt
  rw [Fin.sub_def]; dsimp only
  by_cases hle : b.1 ≤ a.1
  · have hsum : 5 * k - b.1 + a.1 = 5 * k + (a.1 - b.1) := by omega
    have hmod : (5 * k - b.1 + a.1) % (5 * k) = a.1 - b.1 := by
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega
  · have hmod : (5 * k - b.1 + a.1) % (5 * k) = 5 * k - b.1 + a.1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega

/-- Helper: a nonzero multiple of 5 in `Fin (5 * k)` cannot equal `±1, ±2, ±3, ±4`. -/
private lemma not_mod5_of_small_offset {k : ℕ} (hk : 1 ≤ k) {x : Fin (5 * k)}
    (hx5 : x.1 % 5 = 0) :
    let : NeZero (5 * k) := ⟨by omega⟩
    x ≠ 1 ∧ x ≠ -1 ∧ x ≠ 2 ∧ x ≠ -2 ∧ x ≠ 3 ∧ x ≠ -3 ∧ x ≠ 4 ∧ x ≠ -4 := by
  let : NeZero (5 * k) := ⟨by omega⟩
  have h1v : (1 : Fin (5 * k)).1 = 1 := by change 1 % (5 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2v : (2 : Fin (5 * k)).1 = 2 := by change 2 % (5 * k) = 2; exact Nat.mod_eq_of_lt (by omega)
  have h3v : (3 : Fin (5 * k)).1 = 3 := by change 3 % (5 * k) = 3; exact Nat.mod_eq_of_lt (by omega)
  have h4v : (4 : Fin (5 * k)).1 = 4 := by change 4 % (5 * k) = 4; exact Nat.mod_eq_of_lt (by omega)
  have hneg : ∀ y : Fin (5 * k), 1 ≤ y.1 → (-y).1 = 5 * k - y.1 := fun y hy => by
    rw [Fin.val_neg]
    have hy0 : y ≠ 0 := fun h => by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
    split_ifs with h0
    · exact absurd h0 hy0
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Fin.val h; rw [h1v] at this; omega
  · intro h; have := congrArg Fin.val h; rw [hneg 1 (by omega), h1v] at this; omega
  · intro h; have := congrArg Fin.val h; rw [h2v] at this; omega
  · intro h; have := congrArg Fin.val h; rw [hneg 2 (by omega), h2v] at this; omega
  · intro h; have := congrArg Fin.val h; rw [h3v] at this; omega
  · intro h; have := congrArg Fin.val h; rw [hneg 3 (by omega), h3v] at this; omega
  · intro h; have := congrArg Fin.val h; rw [h4v] at this; omega
  · intro h; have := congrArg Fin.val h; rw [hneg 4 (by omega), h4v] at this; omega

lemma modPacking_indep {k : ℕ} (hk : 1 ≤ k) :
    ∀ m₁ ∈ modPacking k, ∀ m₂ ∈ modPacking k, m₁ ≠ m₂ → ¬ (skelGraph k hk).Adj m₁ m₂ := by
  let : NeZero (5 * k) := ⟨by omega⟩
  intro m₁ hm₁ m₂ hm₂ _ hadj
  have h5 := sub_mod5_zero hk (mem_filter.mp hm₂).2 (mem_filter.mp hm₁).2
  have hns := not_mod5_of_small_offset hk h5
  dsimp only [skelGraph] at hadj
  rcases hadj with rfl | rfl | rfl | rfl
  · exact hns.1 (by abel)
  · exact hns.2.1 (by abel)
  · exact hns.2.2.1 (by abel)
  · exact hns.2.2.2.1 (by abel)

lemma modPacking_dist3 {k : ℕ} (hk : 1 ≤ k) :
    ∀ m ∉ modPacking k, ∀ m₁ ∈ modPacking k, ∀ m₂ ∈ modPacking k,
      (skelGraph k hk).Adj m m₁ → (skelGraph k hk).Adj m m₂ → m₁ = m₂ := by
  let : NeZero (5 * k) := ⟨by omega⟩
  have h1v : (1 : Fin (5 * k)).1 = 1 := by change 1 % (5 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2v : (2 : Fin (5 * k)).1 = 2 := by change 2 % (5 * k) = 2; exact Nat.mod_eq_of_lt (by omega)
  have h3v : (3 : Fin (5 * k)).1 = 3 := by change 3 % (5 * k) = 3; exact Nat.mod_eq_of_lt (by omega)
  have h4v : (4 : Fin (5 * k)).1 = 4 := by change 4 % (5 * k) = 4; exact Nat.mod_eq_of_lt (by omega)
  have h2eq : (2 : Fin (5 * k)) = 1 + 1 := by ext; rw [Fin.val_add, h1v, h2v, Nat.mod_eq_of_lt (by omega)]
  have h3eq : (3 : Fin (5 * k)) = 1 + 2 := by ext; rw [Fin.val_add, h1v, h2v, h3v, Nat.mod_eq_of_lt (by omega)]
  have h4eq : (4 : Fin (5 * k)) = 2 + 2 := by ext; rw [Fin.val_add, h2v, h4v, Nat.mod_eq_of_lt (by omega)]
  intro m _ m₁ hm₁ m₂ hm₂ h1 h2
  by_contra hne
  have h5 := sub_mod5_zero hk (mem_filter.mp hm₁).2 (mem_filter.mp hm₂).2
  have hns := not_mod5_of_small_offset hk h5
  dsimp only [skelGraph] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
  · exact hne rfl
  · exact hns.2.2.1 (by rw [h2eq]; abel)
  · exact hns.2.1 (by rw [h2eq]; abel)
  · exact hns.2.2.2.2.1 (by rw [h3eq, h2eq]; abel)
  · exact hns.2.2.2.1 (by rw [h2eq]; abel)
  · exact hne rfl
  · exact hns.2.2.2.2.2.1 (by rw [h3eq, h2eq]; abel)
  · exact hns.1 (by rw [h2eq]; abel)
  · exact hns.1 (by rw [h2eq]; abel)
  · exact hns.2.2.2.2.1 (by rw [h3eq, h2eq]; abel)
  · exact hne rfl
  · exact hns.2.2.2.2.2.2.1 (by rw [h4eq]; abel)
  · exact hns.2.2.2.2.2.1 (by rw [h3eq, h2eq]; abel)
  · exact hns.2.1 (by rw [h2eq]; abel)
  · exact hns.2.2.2.2.2.2.2 (by rw [h4eq]; abel)
  · exact hne rfl

/-- Swap indicator for the single-Euler-circuit seam wiring on `C_{5k}^2`:
- `k` odd (`5*k` odd): swap exits `(out1, out2)` ONLY at block `0`.
- `k` even (`5*k` even): swap exits `(out1, out2)` at blocks `0` and `1`. -/
def isSwapBlock (k : ℕ) (i : Fin (5 * k)) : Bool :=
  i.1 == 0 || ((5 * k) % 2 == 0 && i.1 == 1)

/-- Explicit seam involution on `Fin (5 * k) × Fin 8` (`k ≥ 1`) joining the 4 ports `{0, 1, 2, 7}`
of each block `i` to the 4 neighbors `{i-1, i+1, i-2, i+2}` in `C_{5k}^2` along a single Euler
circuit! Non-port vertices `{3, 4, 5, 6}` are fixed. -/
def obsSeam (k : ℕ) (hk : 1 ≤ k) (x : Fin (5 * k) × Fin 8) : Fin (5 * k) × Fin 8 :=
  letI : NeZero (5 * k) := ⟨by omega⟩
  match x.2 with
  | ⟨0, _⟩ => (x.1 - 1, if isSwapBlock k (x.1 - 1) then 7 else 1)
  | ⟨1, _⟩ => if isSwapBlock k x.1 then (x.1 + 2, 2) else (x.1 + 1, 0)
  | ⟨2, _⟩ => (x.1 - 2, if isSwapBlock k (x.1 - 2) then 1 else 7)
  | ⟨7, _⟩ => if isSwapBlock k x.1 then (x.1 + 1, 0) else (x.1 + 2, 2)
  | _ => x

private lemma obsSeam_0 {k : ℕ} (hk : 1 ≤ k) (i : Fin (5 * k)) :
    let : NeZero (5 * k) := ⟨by omega⟩
    obsSeam k hk (i, 0) = (i - 1, if isSwapBlock k (i - 1) then 7 else 1) := rfl

private lemma obsSeam_1 {k : ℕ} (hk : 1 ≤ k) (i : Fin (5 * k)) :
    let : NeZero (5 * k) := ⟨by omega⟩
    obsSeam k hk (i, 1) = if isSwapBlock k i then (i + 2, 2) else (i + 1, 0) := rfl

private lemma obsSeam_2 {k : ℕ} (hk : 1 ≤ k) (i : Fin (5 * k)) :
    let : NeZero (5 * k) := ⟨by omega⟩
    obsSeam k hk (i, 2) = (i - 2, if isSwapBlock k (i - 2) then 1 else 7) := rfl

private lemma obsSeam_7 {k : ℕ} (hk : 1 ≤ k) (i : Fin (5 * k)) :
    let : NeZero (5 * k) := ⟨by omega⟩
    obsSeam k hk (i, 7) = if isSwapBlock k i then (i + 1, 0) else (i + 2, 2) := rfl

lemma obsSeam_port {k : ℕ} (hk : 1 ≤ k) (i : Fin (5 * k)) {p : Fin 8} (hp : p ∈ blockPorts) :
    (obsSeam k hk (i, p)).2 ∈ blockPorts := by
  have hp4 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 7 := by
    revert hp; fin_cases p <;> decide
  rcases hp4 with rfl | rfl | rfl | rfl
  · rw [obsSeam_0]; dsimp only; cases isSwapBlock k _ <;> decide
  · rw [obsSeam_1]; cases isSwapBlock k _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide
  · rw [obsSeam_2]; dsimp only; cases isSwapBlock k _ <;> decide
  · rw [obsSeam_7]; cases isSwapBlock k _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide

lemma obsSeam_invol {k : ℕ} (hk : 1 ≤ k) (i : Fin (5 * k)) {p : Fin 8} (hp : p ∈ blockPorts) :
    obsSeam k hk (obsSeam k hk (i, p)) = (i, p) := by
  let : NeZero (5 * k) := ⟨by omega⟩
  have hp4 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 7 := by
    revert hp; fin_cases p <;> decide
  rcases hp4 with rfl | rfl | rfl | rfl
  · rw [obsSeam_0]
    cases h : isSwapBlock k (i - 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [obsSeam_1, h]
      simp only [Bool.false_eq_true, ↓reduceIte]; exact Prod.ext (by abel) rfl
    · simp only [↓reduceIte]; rw [obsSeam_7, h]
      simp only [↓reduceIte]; exact Prod.ext (by abel) rfl
  · rw [obsSeam_1]
    cases h : isSwapBlock k i
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [obsSeam_0]
      have hsub : i + 1 - 1 = i := by abel
      rw [hsub, h]; rfl
    · simp only [↓reduceIte]; rw [obsSeam_2]
      have hsub : i + 2 - 2 = i := by abel
      rw [hsub, h]; rfl
  · rw [obsSeam_2]
    cases h : isSwapBlock k (i - 2)
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [obsSeam_7, h]
      simp only [Bool.false_eq_true, ↓reduceIte]; exact Prod.ext (by abel) rfl
    · simp only [↓reduceIte]; rw [obsSeam_1, h]
      simp only [↓reduceIte]; exact Prod.ext (by abel) rfl
  · rw [obsSeam_7]
    cases h : isSwapBlock k i
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [obsSeam_2]
      have hsub : i + 2 - 2 = i := by abel
      rw [hsub, h]; rfl
    · simp only [↓reduceIte]; rw [obsSeam_0]
      have hsub : i + 1 - 1 = i := by abel
      rw [hsub, h]; rfl

lemma obsSeam_skel {k : ℕ} (hk : 1 ≤ k) (i : Fin (5 * k)) {p : Fin 8} (hp : p ∈ blockPorts) :
    (skelGraph k hk).Adj i (obsSeam k hk (i, p)).1 := by
  let : NeZero (5 * k) := ⟨by omega⟩
  have hp4 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 7 := by
    revert hp; fin_cases p <;> decide
  rcases hp4 with rfl | rfl | rfl | rfl
  · rw [obsSeam_0]; exact Or.inr (Or.inl rfl)
  · rw [obsSeam_1]; split_ifs
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
  · rw [obsSeam_2]; exact Or.inr (Or.inr (Or.inr rfl))
  · rw [obsSeam_7]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))

lemma obsSeam_dist_nbr {k : ℕ} (hk : 1 ≤ k) (i : Fin (5 * k))
    {p₁ p₂ : Fin 8} (hp₁ : p₁ ∈ blockPorts) (hp₂ : p₂ ∈ blockPorts)
    (hEq : (obsSeam k hk (i, p₁)).1 = (obsSeam k hk (i, p₂)).1) : p₁ = p₂ := by
  let : NeZero (5 * k) := ⟨by omega⟩
  have h1v : (1 : Fin (5 * k)).1 = 1 := by change 1 % (5 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2v : (2 : Fin (5 * k)).1 = 2 := by change 2 % (5 * k) = 2; exact Nat.mod_eq_of_lt (by omega)
  have hm1v : (-1 : Fin (5 * k)).1 = 5 * k - 1 := by
    rw [Fin.val_neg]
    have hne : (1 : Fin (5 * k)) ≠ 0 := fun h => by have := congrArg Fin.val h; rw [h1v, Fin.val_zero] at this; omega
    split_ifs with h0
    · exact absurd h0 hne
    · rw [h1v]
  have hm2v : (-2 : Fin (5 * k)).1 = 5 * k - 2 := by
    rw [Fin.val_neg]
    have hne : (2 : Fin (5 * k)) ≠ 0 := fun h => by have := congrArg Fin.val h; rw [h2v, Fin.val_zero] at this; omega
    split_ifs with h0
    · exact absurd h0 hne
    · rw [h2v]
  have hne_pair : ∀ a b : Fin (5 * k), i + a = i + b → a.1 = b.1 := fun a b h =>
    congrArg Fin.val (add_left_cancel h)
  have hp1_4 : p₁ = 0 ∨ p₁ = 1 ∨ p₁ = 2 ∨ p₁ = 7 := by revert hp₁; fin_cases p₁ <;> decide
  have hp2_4 : p₂ = 0 ∨ p₂ = 1 ∨ p₂ = 2 ∨ p₂ = 7 := by revert hp₂; fin_cases p₂ <;> decide
  have hfst0 : (obsSeam k hk (i, 0)).1 = i + (-1) := by rw [obsSeam_0]; dsimp only; abel
  have hfst2 : (obsSeam k hk (i, 2)).1 = i + (-2) := by rw [obsSeam_2]; dsimp only; abel
  have hfst1 : (obsSeam k hk (i, 1)).1 = if isSwapBlock k i then i + 2 else i + 1 := by
    rw [obsSeam_1]; split_ifs <;> rfl
  have hfst7 : (obsSeam k hk (i, 7)).1 = if isSwapBlock k i then i + 1 else i + 2 := by
    rw [obsSeam_7]; split_ifs <;> rfl
  rcases hp1_4 with rfl | rfl | rfl | rfl <;> rcases hp2_4 with rfl | rfl | rfl | rfl
  · rfl
  · rw [hfst0, hfst1] at hEq; split_ifs at hEq <;> (have := hne_pair _ _ hEq; omega)
  · rw [hfst0, hfst2] at hEq; have := hne_pair _ _ hEq; omega
  · rw [hfst0, hfst7] at hEq; split_ifs at hEq <;> (have := hne_pair _ _ hEq; omega)
  · rw [hfst1, hfst0] at hEq; split_ifs at hEq <;> (have := hne_pair _ _ hEq; omega)
  · rfl
  · rw [hfst1, hfst2] at hEq; split_ifs at hEq <;> (have := hne_pair _ _ hEq; omega)
  · rw [hfst1, hfst7] at hEq; split_ifs at hEq <;> (have := hne_pair _ _ hEq; omega)
  · rw [hfst2, hfst0] at hEq; have := hne_pair _ _ hEq; omega
  · rw [hfst2, hfst1] at hEq; split_ifs at hEq <;> (have := hne_pair _ _ hEq; omega)
  · rfl
  · rw [hfst2, hfst7] at hEq; split_ifs at hEq <;> (have := hne_pair _ _ hEq; omega)
  · rw [hfst7, hfst0] at hEq; split_ifs at hEq <;> (have := hne_pair _ _ hEq; omega)
  · rw [hfst7, hfst1] at hEq; split_ifs at hEq <;> (have := hne_pair _ _ hEq; omega)
  · rw [hfst7, hfst2] at hEq; split_ifs at hEq <;> (have := hne_pair _ _ hEq; omega)
  · rfl

/-- The fixed simple 4-regular lifted graph `weakObsGraph k` of order `40 * k` (`k ≥ 1`). -/
def weakObsGraph (k : ℕ) (hk : 1 ≤ k) : SimpleGraph (Fin (5 * k) × Fin 8) where
  Adj x y :=
    (x.1 = y.1 ∧ localAdjBool x.2 y.2 = true) ∨
    (isBlockPort x.2 = true ∧ obsSeam k hk x = y)
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, hloc⟩ | ⟨hp, hseam⟩
    · exact Or.inl ⟨h1.symm, by rw [localAdjBool_symm]; exact hloc⟩
    · subst hseam
      have hpm : x.2 ∈ blockPorts := (mem_blockPorts_iff x.2).mpr hp
      exact Or.inr ⟨(mem_blockPorts_iff _).mp (obsSeam_port hk x.1 hpm),
        obsSeam_invol hk x.1 hpm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, hloc⟩ | ⟨hp, hseam⟩
    · rw [localAdjBool_irrefl] at hloc; exact Bool.noConfusion hloc
    · have hpm : x.2 ∈ blockPorts := (mem_blockPorts_iff x.2).mpr hp
      have hadj := obsSeam_skel hk x.1 hpm
      have h1 : (obsSeam k hk x).1 = x.1 := congrArg Prod.fst hseam
      rw [h1] at hadj
      exact (skelGraph k hk).loopless.irrefl x.1 hadj⟩

/-- `weakObsGraph k` is 4-regular at every vertex of `Fin (5 * k) × Fin 8`. -/
theorem weakObsGraph_isFourRegular (k : ℕ) (hk : 1 ≤ k) :
    IsFourRegularSimple (weakObsGraph k hk) := by
  classical
  intro ⟨i, b⟩
  rw [SimpleGraph.degree]
  let locN : Finset (Fin (5 * k) × Fin 8) :=
    (univ.filter fun c : Fin 8 => localAdjBool b c = true).map
      ⟨fun c => (i, c), fun _ _ h => (Prod.mk.inj h).2⟩
  by_cases hp : isBlockPort b = true
  · have hnot : obsSeam k hk (i, b) ∉ locN := by
      intro hm
      rcases mem_map.mp hm with ⟨c, _, hEq⟩
      have h1 : (obsSeam k hk (i, b)).1 = i := (congrArg Prod.fst hEq).symm
      have hadj := obsSeam_skel hk i ((mem_blockPorts_iff b).mpr hp)
      rw [h1] at hadj
      exact (skelGraph k hk).loopless.irrefl i hadj
    have hset : (weakObsGraph k hk).neighborFinset (i, b) = insert (obsSeam k hk (i, b)) locN := by
      ext ⟨j, c⟩
      rw [SimpleGraph.mem_neighborFinset]
      simp only [weakObsGraph, mem_insert, locN, mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨rfl, hloc⟩ | ⟨_, hEq⟩)
        · exact Or.inr ⟨c, hloc, rfl⟩
        · exact Or.inl hEq.symm
      · rintro (hEq | ⟨c', hloc, hEq⟩)
        · exact Or.inr ⟨hp, hEq.symm⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact Or.inl ⟨rfl, hloc⟩
    rw [hset, card_insert_of_notMem hnot, card_map, localAdjBool_deg b, hp]; decide
  · have hp_f : isBlockPort b = false := Bool.eq_false_iff.mpr hp
    have hset : (weakObsGraph k hk).neighborFinset (i, b) = locN := by
      ext ⟨j, c⟩
      rw [SimpleGraph.mem_neighborFinset]
      simp only [weakObsGraph, hp_f, Bool.false_eq_true, false_and, or_false, locN, mem_map,
        mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨rfl, hloc⟩; exact ⟨c, hloc, rfl⟩
      · rintro ⟨c', hloc, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨rfl, hloc⟩
    rw [hset, card_map, localAdjBool_deg b, hp_f]; decide

/-- Block cover choice for assignment `f : Fin k → Fin 7` on `Fin (5 * k)`:
packed blocks `5 * t` receive variant `f t`; all non-packed blocks keep ordinary cover `0`. -/
def blockVariant (k : ℕ) (f : Fin k → Fin 7) (i : Fin (5 * k)) : Fin 7 :=
  if i.1 % 5 = 0 then f ⟨i.1 / 5, by have := i.isLt; omega⟩ else 0

/-- Edge set of the Hamilton cycle of `weakObsGraph k` determined by `f : Fin k → Fin 7`. -/
noncomputable def obsCycleEdges (k : ℕ) (hk : 1 ≤ k) (f : Fin k → Fin 7) :
    Finset (Sym2 (Fin (5 * k) × Fin 8)) := by
  classical
  have hflip : ∀ a b : Fin (5 * k) × Fin 8,
      ((a.1 = b.1 ∧ variantRedBool (blockVariant k f a.1) a.2 b.2 = true) ∨
        (isBlockPort a.2 = true ∧ obsSeam k hk a = b)) →
      ((b.1 = a.1 ∧ variantRedBool (blockVariant k f b.1) b.2 a.2 = true) ∨
        (isBlockPort b.2 = true ∧ obsSeam k hk b = a)) := by
    intro a b h
    rcases h with ⟨h1, hred⟩ | ⟨hp, hEq⟩
    · exact Or.inl ⟨h1.symm, by rw [← h1, variantRedBool_symm]; exact hred⟩
    · subst hEq
      have hpm : a.2 ∈ blockPorts := (mem_blockPorts_iff a.2).mpr hp
      exact Or.inr ⟨(mem_blockPorts_iff _).mp (obsSeam_port hk a.1 hpm),
        obsSeam_invol hk a.1 hpm⟩
  exact (weakObsGraph k hk).edgeFinset.filter fun e =>
    Sym2.lift ⟨fun x y =>
      (x.1 = y.1 ∧ variantRedBool (blockVariant k f x.1) x.2 y.2 = true) ∨
      (isBlockPort x.2 = true ∧ obsSeam k hk x = y),
      fun x y => propext ⟨hflip x y, hflip y x⟩⟩ e

lemma mem_obsCycleEdges_iff (k : ℕ) (hk : 1 ≤ k) (f : Fin k → Fin 7)
    (x y : Fin (5 * k) × Fin 8) :
    s(x, y) ∈ obsCycleEdges k hk f ↔
      (x.1 = y.1 ∧ variantRedBool (blockVariant k f x.1) x.2 y.2 = true) ∨
      (isBlockPort x.2 = true ∧ obsSeam k hk x = y) := by
  classical
  unfold obsCycleEdges
  simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.lift_mk, and_iff_right_iff_imp]
  rintro (⟨h1, hred⟩ | ⟨hp, hEq⟩)
  · exact Or.inl ⟨h1, variantRedBool_sub_local _ _ _ hred⟩
  · exact Or.inr ⟨hp, hEq⟩

/-- Every assignment `f : Fin k → Fin 7` yields a valid Hamilton cycle `obsCycleEdges k hk f`
of `weakObsGraph k`. -/
theorem obsCycleEdges_isHamilton (k : ℕ) (hk : 1 ≤ k) (f : Fin k → Fin 7) :
    IsHamiltonCycleEdges (weakObsGraph k hk) (obsCycleEdges k hk f) := by
  classical
  let : NeZero (5 * k) := ⟨by omega⟩
  let H := SimpleGraph.fromEdgeSet (obsCycleEdges k hk f : Set (Sym2 (Fin (5 * k) × Fin 8)))
  have hadj_H : ∀ x y : Fin (5 * k) × Fin 8, H.Adj x y ↔
      (x.1 = y.1 ∧ variantRedBool (blockVariant k f x.1) x.2 y.2 = true) ∨
      (isBlockPort x.2 = true ∧ obsSeam k hk x = y) := fun x y => by
    simp only [H, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, mem_obsCycleEdges_iff,
      and_iff_left_iff_imp]
    rintro (⟨h1, hred⟩ | ⟨hp, hEq⟩)
    · intro hxy; subst hxy; rw [variantRedBool_irrefl] at hred; exact Bool.noConfusion hred
    · intro hxy; subst hxy
      have hpm : x.2 ∈ blockPorts := (mem_blockPorts_iff x.2).mpr hp
      have h1 : (obsSeam k hk x).1 = x.1 := congrArg Prod.fst hEq
      have hadj := obsSeam_skel hk x.1 hpm
      rw [h1] at hadj
      exact (skelGraph k hk).loopless.irrefl x.1 hadj
  refine ⟨?_, ?_, ?_⟩
  · -- Subset of `(weakObsGraph k hk).edgeSet`
    intro e he
    exact SimpleGraph.mem_edgeFinset.mp (mem_filter.mp he).1
  · -- Connectivity of `H` via explicit single Euler circuit on `C_{5k}^2`!
    -- Step A: Inside every block `i`, every vertex reaches `(i, 0)` or `(i, 2)`, and `(i,0)~(i,1)`, `(i,2)~(i,7)`.
    have hblock_reach1 : ∀ (i : Fin (5 * k)), ∀ b ∈ variantPath1 (blockVariant k f i),
        H.Reachable (i, 0) (i, b) := fun i b hb =>
      reachable_of_listPairs H (fun c => (i, c)) (variantPath1 (blockVariant k f i))
        (fun e he => (hadj_H _ _).mpr (Or.inl ⟨rfl, listPairs_sub_variantRed1 _ e he⟩))
        0 (variantPaths_endpoints_and_cover _).1 b hb
    have hblock_reach2 : ∀ (i : Fin (5 * k)), ∀ b ∈ variantPath2 (blockVariant k f i),
        H.Reachable (i, 2) (i, b) := fun i b hb =>
      reachable_of_listPairs H (fun c => (i, c)) (variantPath2 (blockVariant k f i))
        (fun e he => (hadj_H _ _).mpr (Or.inl ⟨rfl, listPairs_sub_variantRed2 _ e he⟩))
        2 (variantPaths_endpoints_and_cover _).2.2.1 b hb
    have h01 : ∀ i : Fin (5 * k), H.Reachable (i, 0) (i, 1) := fun i =>
      hblock_reach1 i 1 (List.mem_of_getLast? (variantPaths_endpoints_and_cover _).2.1)
    have h27 : ∀ i : Fin (5 * k), H.Reachable (i, 2) (i, 7) := fun i =>
      hblock_reach2 i 7 (List.mem_of_getLast? (variantPaths_endpoints_and_cover _).2.2.2.1)
    have hseam_step : ∀ (i : Fin (5 * k)) (p : Fin 8), isBlockPort p = true →
        H.Reachable (i, p) (obsSeam k hk (i, p)) := fun i p hp =>
      SimpleGraph.Adj.reachable ((hadj_H _ _).mpr (Or.inr ⟨hp, rfl⟩))
    have h1_val : (1 : Fin (5 * k)).val = 1 := by
      change 1 % (5 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
    have h2_val : (2 : Fin (5 * k)).val = 2 := by
      change 2 % (5 * k) = 2; exact Nat.mod_eq_of_lt (by omega)
    -- Step B: All `(i, 0)` and `(i, 2)` reach `(0, 0)`!
    have hport_to_00 : ∀ i : Fin (5 * k), H.Reachable (0, 0) (i, 0) ∧ H.Reachable (0, 0) (i, 2) := by
      -- Two transitions per block depending on `isSwapBlock k i`:
      have hswap_t1 : ∀ i : Fin (5 * k), isSwapBlock k i = true →
          H.Reachable (i, 0) (i + 2, 2) := fun i hs => by
        have hs1 := hseam_step i 1 (by decide)
        rw [obsSeam_1, hs] at hs1; simp only [↓reduceIte] at hs1
        exact (h01 i).trans hs1
      have hswap_t2 : ∀ i : Fin (5 * k), isSwapBlock k i = true →
          H.Reachable (i, 2) (i + 1, 0) := fun i hs => by
        have hs7 := hseam_step i 7 (by decide)
        rw [obsSeam_7, hs] at hs7; simp only [↓reduceIte] at hs7
        exact (h27 i).trans hs7
      have hnoswap_t1 : ∀ i : Fin (5 * k), isSwapBlock k i = false →
          H.Reachable (i, 0) (i + 1, 0) := fun i hs => by
        have hs1 := hseam_step i 1 (by decide)
        rw [obsSeam_1, hs] at hs1; simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        exact (h01 i).trans hs1
      have hnoswap_t2 : ∀ i : Fin (5 * k), isSwapBlock k i = false →
          H.Reachable (i, 2) (i + 2, 2) := fun i hs => by
        have hs7 := hseam_step i 7 (by decide)
        rw [obsSeam_7, hs] at hs7; simp only [Bool.false_eq_true, ↓reduceIte] at hs7
        exact (h27 i).trans hs7
      have hswap0 : isSwapBlock k 0 = true := by unfold isSwapBlock; simp
      by_cases heven : (5 * k) % 2 = 0
      · -- Case `5 * k` even: `isSwapBlock` is true at `0` and `1`, false at `2 .. 5k - 1`!
        have hswap1 : isSwapBlock k ⟨1, by omega⟩ = true := by
          unfold isSwapBlock; simp [heven]
        have hnoswap_ge2 : ∀ i : Fin (5 * k), 2 ≤ i.1 → isSwapBlock k i = false := fun i hi => by
          unfold isSwapBlock
          have h0 : ¬ (i.1 = 0) := by omega
          have h1 : ¬ (i.1 = 1) := by omega
          simp [h0, h1]
        -- Even `2*t` (`1 ≤ t`, `2*t ≤ 5k`) reach `(0, 0) ~> (⟨(2*t) % (5*k), _⟩, 2)`!
        have heven_reach : ∀ t : ℕ, 1 ≤ t → 2 * t ≤ 5 * k →
            H.Reachable (0, 0) (⟨(2 * t) % (5 * k), Nat.mod_lt _ (by omega)⟩, 2) := by
          intro t ht1 htle
          induction t with
          | zero => omega
          | succ s ih =>
            by_cases hs0 : s = 0
            · subst hs0
              have hstep := hswap_t1 0 hswap0
              have heq : (0 : Fin (5 * k)) + 2 = ⟨(2 * 1) % (5 * k), Nat.mod_lt _ (by omega)⟩ := by
                ext; rw [zero_add, h2_val]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
              rwa [heq] at hstep
            · have hr := ih (by omega) (by omega)
              have hmod : (2 * s) % (5 * k) = 2 * s := Nat.mod_eq_of_lt (by omega)
              let cur : Fin (5 * k) := ⟨2 * s, by omega⟩
              have hr' : H.Reachable (0, 0) (cur, 2) := by
                convert hr using 2; ext; dsimp only [cur]; rw [hmod]
              have hstep := hnoswap_t2 cur (hnoswap_ge2 cur (by dsimp [cur]; omega))
              have hnext : cur + 2 = ⟨(2 * (s + 1)) % (5 * k), Nat.mod_lt _ (by omega)⟩ := by
                ext; rw [Fin.val_add, h2_val]; dsimp only [cur]; rw [show 2 * s + 2 = 2 * (s + 1) by omega]
              exact hr'.trans (hnext ▸ hstep)
        have h02 : H.Reachable (0, 0) (0, 2) := by
          have hr := heven_reach ((5 * k) / 2) (by omega) (by omega)
          have hmul : 2 * (5 * k / 2) = 5 * k := by omega
          have h0eq : (⟨(2 * (5 * k / 2)) % (5 * k), Nat.mod_lt _ (by omega)⟩ : Fin (5 * k)) = 0 := by
            ext; dsimp only; rw [hmul, Nat.mod_self]; rfl
          rwa [h0eq] at hr
        have h10 : H.Reachable (0, 0) (⟨1, by omega⟩, 0) := by
          have hstep := hswap_t2 0 hswap0
          have h1eq : (0 : Fin (5 * k)) + 1 = ⟨1, by omega⟩ := by ext; rw [zero_add, h1_val]
          exact h02.trans (h1eq ▸ hstep)
        -- Odd `2*t + 1` (`1 ≤ t`, `2*t + 1 ≤ 5k + 1`) reach `(0, 0) ~> (⟨(2*t + 1) % (5*k), _⟩, 2)`!
        have hodd_reach : ∀ t : ℕ, 1 ≤ t → 2 * t + 1 ≤ 5 * k + 1 →
            H.Reachable (0, 0) (⟨(2 * t + 1) % (5 * k), Nat.mod_lt _ (by omega)⟩, 2) := by
          intro t ht1 htle
          induction t with
          | zero => omega
          | succ s ih =>
            by_cases hs0 : s = 0
            · subst hs0
              have hstep := hswap_t1 ⟨1, by omega⟩ hswap1
              have h3eq : (⟨1, by omega⟩ : Fin (5 * k)) + 2 = ⟨(2 * 1 + 1) % (5 * k), Nat.mod_lt _ (by omega)⟩ := by
                ext; rw [Fin.val_add, h2_val]
              exact h10.trans (h3eq ▸ hstep)
            · have hr := ih (by omega) (by omega)
              have hmod : (2 * s + 1) % (5 * k) = 2 * s + 1 := Nat.mod_eq_of_lt (by omega)
              let cur : Fin (5 * k) := ⟨2 * s + 1, by omega⟩
              have hr' : H.Reachable (0, 0) (cur, 2) := by
                convert hr using 2; ext; dsimp only [cur]; rw [hmod]
              have hstep := hnoswap_t2 cur (hnoswap_ge2 cur (by dsimp [cur]; omega))
              have hnext : cur + 2 = ⟨(2 * (s + 1) + 1) % (5 * k), Nat.mod_lt _ (by omega)⟩ := by
                ext; rw [Fin.val_add, h2_val]; dsimp only [cur]; rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega]
              exact hr'.trans (hnext ▸ hstep)
        have h12 : H.Reachable (0, 0) (⟨1, by omega⟩, 2) := by
          have hr := hodd_reach ((5 * k) / 2) (by omega) (by omega)
          have h1eq : (⟨(2 * (5 * k / 2) + 1) % (5 * k), Nat.mod_lt _ (by omega)⟩ : Fin (5 * k)) = ⟨1, by omega⟩ := by
            ext; dsimp only
            rw [show 2 * (5 * k / 2) + 1 = 5 * k + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rwa [h1eq] at hr
        have h20 : H.Reachable (0, 0) (⟨2, by omega⟩, 0) := by
          have hstep := hswap_t2 ⟨1, by omega⟩ hswap1
          have h2eq : (⟨1, by omega⟩ : Fin (5 * k)) + 1 = ⟨2, by omega⟩ := by
            ext; rw [Fin.val_add, h1_val]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
          exact h12.trans (h2eq ▸ hstep)
        have hge2_0 : ∀ j : ℕ, 2 ≤ j → (hj : j < 5 * k) → H.Reachable (0, 0) (⟨j, hj⟩, 0) := by
          intro j hj2 hjlt
          induction j with
          | zero => omega
          | succ m ih =>
            by_cases hm1 : m = 1
            · subst hm1; exact h20
            · have hr := ih (by omega) (by omega)
              have hstep := hnoswap_t1 ⟨m, by omega⟩ (hnoswap_ge2 ⟨m, by omega⟩ (by dsimp only; omega))
              have hnext : (⟨m, by omega⟩ : Fin (5 * k)) + 1 = ⟨m + 1, hjlt⟩ := by
                ext; rw [Fin.val_add, h1_val]; dsimp only; exact Nat.mod_eq_of_lt hjlt
              exact hr.trans (hnext ▸ hstep)
        intro ⟨m, hm⟩
        constructor
        · by_cases hm0 : m = 0
          · subst hm0; exact .refl _
          · by_cases hm1 : m = 1
            · subst hm1; exact h10
            · exact hge2_0 m (by omega) hm
        · by_cases hm0 : m = 0
          · subst hm0; exact h02
          · by_cases hm1 : m = 1
            · subst hm1; exact h12
            · by_cases hmp : m % 2 = 0
              · have hr := heven_reach (m / 2) (by omega) (by omega)
                have hmeq : (⟨(2 * (m / 2)) % (5 * k), Nat.mod_lt _ (by omega)⟩ : Fin (5 * k)) = ⟨m, hm⟩ := by
                  ext; dsimp only; rw [show 2 * (m / 2) = m by omega, Nat.mod_eq_of_lt hm]
                rwa [hmeq] at hr
              · have hr := hodd_reach (m / 2) (by omega) (by omega)
                have hmeq : (⟨(2 * (m / 2) + 1) % (5 * k), Nat.mod_lt _ (by omega)⟩ : Fin (5 * k)) = ⟨m, hm⟩ := by
                  ext; dsimp only; rw [show 2 * (m / 2) + 1 = m by omega, Nat.mod_eq_of_lt hm]
                rwa [hmeq] at hr
      · -- Case `5 * k` odd: `isSwapBlock` is true ONLY at `0`!
        have hnoswap_pos : ∀ i : Fin (5 * k), 1 ≤ i.1 → isSwapBlock k i = false := fun i hi => by
          unfold isSwapBlock
          have h0 : ¬ (i.1 = 0) := by omega
          simp [h0, heven]
        -- Dist-2 cycle hits `(⟨(2*t) % (5*k), _⟩, 2)` for ALL `1 ≤ t ≤ 5*k`!
        have hdist2_reach : ∀ t : ℕ, 1 ≤ t → t ≤ 5 * k →
            H.Reachable (0, 0) (⟨(2 * t) % (5 * k), Nat.mod_lt _ (by omega)⟩, 2) := by
          intro t ht1 htle
          induction t with
          | zero => omega
          | succ s ih =>
            by_cases hs0 : s = 0
            · subst hs0
              have hstep := hswap_t1 0 hswap0
              have h2eq : (0 : Fin (5 * k)) + 2 = ⟨(2 * 1) % (5 * k), Nat.mod_lt _ (by omega)⟩ := by
                ext; rw [zero_add, h2_val]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
              rwa [h2eq] at hstep
            · have hr := ih (by omega) (by omega)
              let cur : Fin (5 * k) := ⟨(2 * s) % (5 * k), Nat.mod_lt _ (by omega)⟩
              have hcur_pos : 1 ≤ cur.1 := by
                dsimp only [cur]
                by_contra h0
                have hdiv : 5 * k ∣ 2 * s := Nat.dvd_of_mod_eq_zero (by omega)
                rcases hdiv with ⟨q, hq⟩
                have hq_ge2 : 2 ≤ q := by
                  by_contra hlt
                  have h01 : q = 0 ∨ q = 1 := by omega
                  rcases h01 with rfl | rfl <;> omega
                have h2s_ge : 2 * (5 * k) ≤ 2 * s := by
                  rw [hq, mul_comm (5 * k) q]; exact Nat.mul_le_mul_right (5 * k) hq_ge2
                omega
              have hstep := hnoswap_t2 cur (hnoswap_pos cur hcur_pos)
              have hnext : cur + 2 = ⟨(2 * (s + 1)) % (5 * k), Nat.mod_lt _ (by omega)⟩ := by
                ext; rw [Fin.val_add, h2_val]; dsimp only [cur]
                rw [Nat.mod_add_mod, show 2 * s + 2 = 2 * (s + 1) by omega]
              exact hr.trans (hnext ▸ hstep)
        have h02 : H.Reachable (0, 0) (0, 2) := by
          have hr := hdist2_reach (5 * k) (by omega) (le_refl _)
          have h0eq : (⟨(2 * (5 * k)) % (5 * k), Nat.mod_lt _ (by omega)⟩ : Fin (5 * k)) = 0 := by
            ext; dsimp only; rw [Nat.mul_mod_left]; rfl
          rwa [h0eq] at hr
        have h10 : H.Reachable (0, 0) (⟨1, by omega⟩, 0) := by
          have hstep := hswap_t2 0 hswap0
          have h1eq : (0 : Fin (5 * k)) + 1 = ⟨1, by omega⟩ := by ext; rw [zero_add, h1_val]
          exact h02.trans (h1eq ▸ hstep)
        have hpos_0 : ∀ j : ℕ, 1 ≤ j → (hj : j < 5 * k) → H.Reachable (0, 0) (⟨j, hj⟩, 0) := by
          intro j hj1 hjlt
          induction j with
          | zero => omega
          | succ m ih =>
            by_cases hm0 : m = 0
            · subst hm0; exact h10
            · have hr := ih (by omega) (by omega)
              have hstep := hnoswap_t1 ⟨m, by omega⟩ (hnoswap_pos ⟨m, by omega⟩ (by dsimp only; omega))
              have hnext : (⟨m, by omega⟩ : Fin (5 * k)) + 1 = ⟨m + 1, hjlt⟩ := by
                ext; rw [Fin.val_add, h1_val]; dsimp only; exact Nat.mod_eq_of_lt hjlt
              exact hr.trans (hnext ▸ hstep)
        intro ⟨m, hm⟩
        constructor
        · by_cases hm0 : m = 0
          · subst hm0; exact .refl _
          · exact hpos_0 m (by omega) hm
        · by_cases hm0 : m = 0
          · subst hm0; exact h02
          · by_cases hmp : m % 2 = 0
            · have hr := hdist2_reach (m / 2) (by omega) (by omega)
              have hmeq : (⟨(2 * (m / 2)) % (5 * k), Nat.mod_lt _ (by omega)⟩ : Fin (5 * k)) = ⟨m, hm⟩ := by
                ext; dsimp only; rw [show 2 * (m / 2) = m by omega, Nat.mod_eq_of_lt hm]
              rwa [hmeq] at hr
            · have hr := hdist2_reach ((m + 5 * k) / 2) (by omega) (by omega)
              have hmeq : (⟨(2 * ((m + 5 * k) / 2)) % (5 * k), Nat.mod_lt _ (by omega)⟩ : Fin (5 * k)) = ⟨m, hm⟩ := by
                ext; dsimp only
                rw [show 2 * ((m + 5 * k) / 2) = m + 5 * k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
              rwa [hmeq] at hr
    have hall_from_00 : ∀ x : Fin (5 * k) × Fin 8, H.Reachable (0, 0) x := by
      intro ⟨i, b⟩
      rcases (variantPaths_endpoints_and_cover (blockVariant k f i)).2.2.2.2 b with h1 | h2
      · exact (hport_to_00 i).1.trans (hblock_reach1 i b h1)
      · exact (hport_to_00 i).2.trans (hblock_reach2 i b h2)
    have : Nonempty (Fin (5 * k) × Fin 8) := ⟨(0, 0)⟩
    exact SimpleGraph.Connected.mk fun u v => (hall_from_00 u).symm.trans (hall_from_00 v)
  · -- Degree 2 at every vertex `(i, b)` in `obsCycleEdges k hk f`!
    intro ⟨i, b⟩
    let locR : Finset (Sym2 (Fin (5 * k) × Fin 8)) :=
      (univ.filter fun c : Fin 8 => variantRedBool (blockVariant k f i) b c = true).image
        fun c => s((i, b), (i, c))
    have hlocR_card : locR.card = if isBlockPort b then 1 else 2 := by
      rw [Finset.card_image_of_injOn]
      · exact variantRedBool_deg (blockVariant k f i) b
      · intro c₁ _ c₂ _ hEq
        rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (Prod.mk.inj h2).2
        · exfalso
          have hbc : b = c₂ := (Prod.mk.inj h1).2
          have hmem : c₁ ∈ univ.filter fun c : Fin 8 => variantRedBool (blockVariant k f i) b c = true := by assumption
          have hmem2 : c₂ ∈ univ.filter fun c : Fin 8 => variantRedBool (blockVariant k f i) b c = true := by assumption
          have hred := (mem_filter.mp hmem2).2
          rw [← hbc, variantRedBool_irrefl] at hred; exact Bool.noConfusion hred
    by_cases hp : isBlockPort b = true
    · have hnot : s((i, b), obsSeam k hk (i, b)) ∉ locR := by
        intro hm
        rcases mem_image.mp hm with ⟨c, _, hEq⟩
        have hskel := obsSeam_skel hk i ((mem_blockPorts_iff b).mpr hp)
        rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · have hfst : (obsSeam k hk (i, b)).1 = i := (congrArg Prod.fst h2).symm
          rw [hfst] at hskel
          exact (skelGraph k hk).loopless.irrefl i hskel
        · have hfst : (obsSeam k hk (i, b)).1 = i := (congrArg Prod.fst h1).symm
          rw [hfst] at hskel
          exact (skelGraph k hk).loopless.irrefl i hskel
      have hfilt : ((obsCycleEdges k hk f).filter fun e => (i, b) ∈ e) =
          insert s((i, b), obsSeam k hk (i, b)) locR := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [mem_filter, mem_obsCycleEdges_iff, Sym2.mem_iff, mem_insert, locR, mem_image,
            mem_univ, true_and]
          constructor
          · rintro ⟨hmem, rfl | rfl⟩
            · rcases hmem with ⟨h1, hred⟩ | ⟨_, rfl⟩
              · right; exact ⟨v.2, hred, by rw [show v = (i, v.2) from Prod.ext h1.symm rfl]⟩
              · left; rfl
            · rcases hmem with ⟨h1, hred⟩ | ⟨hpu, hEq⟩
              · right; refine ⟨u.2, ?_, by rw [Sym2.eq_swap, show u = (i, u.2) from Prod.ext h1 rfl]⟩
                rw [h1, variantRedBool_symm] at hred; exact hred
              · left
                have hpm := (mem_blockPorts_iff u.2).mpr hpu
                have hu : obsSeam k hk (i, b) = u := by rw [← hEq]; exact obsSeam_invol hk u.1 hpm
                rw [hu, Sym2.eq_swap]
          · rintro (hEq | ⟨c, hred, hEq⟩)
            · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨Or.inr ⟨hp, rfl⟩, Or.inl rfl⟩
              · have hpm := (mem_blockPorts_iff b).mpr hp
                exact ⟨Or.inr ⟨(mem_blockPorts_iff _).mp (obsSeam_port hk i hpm),
                  obsSeam_invol hk i hpm⟩, Or.inr rfl⟩
            · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨Or.inl ⟨rfl, hred⟩, Or.inl rfl⟩
              · exact ⟨Or.inl ⟨rfl, by rw [variantRedBool_symm]; exact hred⟩, Or.inr rfl⟩
      rw [hfilt, card_insert_of_notMem hnot, hlocR_card, hp]; decide
    · have hp_f : isBlockPort b = false := Bool.eq_false_iff.mpr hp
      have hfilt : ((obsCycleEdges k hk f).filter fun e => (i, b) ∈ e) = locR := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [mem_filter, mem_obsCycleEdges_iff, Sym2.mem_iff, locR, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨hmem, rfl | rfl⟩
            · rcases hmem with ⟨h1, hred⟩ | ⟨hp', _⟩
              · exact ⟨v.2, hred, by rw [show v = (i, v.2) from Prod.ext h1.symm rfl]⟩
              · exact absurd hp' hp
            · rcases hmem with ⟨h1, hred⟩ | ⟨hpu, hEq⟩
              · refine ⟨u.2, ?_, by rw [Sym2.eq_swap, show u = (i, u.2) from Prod.ext h1 rfl]⟩
                rw [h1, variantRedBool_symm] at hred; exact hred
              · exfalso
                have hpm := (mem_blockPorts_iff u.2).mpr hpu
                have hp2 := obsSeam_port hk u.1 hpm
                rw [hEq] at hp2
                exact hp ((mem_blockPorts_iff b).mp hp2)
          · rintro ⟨c, hred, hEq⟩
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inl ⟨rfl, hred⟩, Or.inl rfl⟩
            · exact ⟨Or.inl ⟨rfl, by rw [variantRedBool_symm]; exact hred⟩, Or.inr rfl⟩
      rw [hfilt, hlocR_card, hp_f]; decide

/-- Distinct variant assignments `f₁ ≠ f₂ : Fin k → Fin 7` produce strictly distinct Hamilton
cycle edge sets `obsCycleEdges k hk f₁ ≠ obsCycleEdges k hk f₂`. -/
theorem obsCycleEdges_injective (k : ℕ) (hk : 1 ≤ k) :
    Function.Injective (obsCycleEdges k hk) := by
  intro f₁ f₂ hEq
  funext t
  by_contra hne
  have hdiff : ¬ (∀ a b : Fin 8, variantRedBool (f₁ t) a b = variantRedBool (f₂ t) a b) :=
    fun hall => hne (variantRedBool_injective (f₁ t) (f₂ t) hall)
  push Not at hdiff
  obtain ⟨a, b, hab⟩ := hdiff
  let i : Fin (5 * k) := ⟨5 * t.1, by have := t.isLt; omega⟩
  have hbv1 : blockVariant k f₁ i = f₁ t := by
    unfold blockVariant; dsimp only [i]
    have h0 : (5 * t.1) % 5 = 0 := by omega
    simp only [h0, ↓reduceIte]; congr 1; ext; dsimp only; omega
  have hbv2 : blockVariant k f₂ i = f₂ t := by
    unfold blockVariant; dsimp only [i]
    have h0 : (5 * t.1) % 5 = 0 := by omega
    simp only [h0, ↓reduceIte]; congr 1; ext; dsimp only; omega
  have hmem := Finset.ext_iff.mp hEq s((i, a), (i, b))
  rw [mem_obsCycleEdges_iff, mem_obsCycleEdges_iff, hbv1, hbv2] at hmem
  have hnot_seam : ¬ (isBlockPort a = true ∧ obsSeam k hk (i, a) = (i, b)) := by
    rintro ⟨hpa, hse⟩
    have h1 : (obsSeam k hk (i, a)).1 = i := congrArg Prod.fst hse
    have hadj := obsSeam_skel hk i ((mem_blockPorts_iff a).mpr hpa)
    rw [h1] at hadj
    exact (skelGraph k hk).loopless.irrefl i hadj
  simp only [hnot_seam, or_false, true_and] at hmem
  cases h1 : variantRedBool (f₁ t) a b <;> cases h2 : variantRedBool (f₂ t) a b
  · exact hab (h1.trans h2.symm)
  · have := hmem.mpr h2; rw [h1] at this; exact Bool.noConfusion this
  · have := hmem.mp h1; rw [h2] at this; exact Bool.noConfusion this
  · exact hab (h1.trans h2.symm)

/-- **Every** Hamilton cycle `obsCycleEdges k hk f` (`f : Fin k → Fin 7`) admits NO nonempty
weakly blue-dominating `R`-independent set in `weakObsGraph k`! -/
theorem obsCycleEdges_no_weak_dom (k : ℕ) (hk : 1 ≤ k) (f : Fin k → Fin 7) :
    ∀ S : Finset (Fin (5 * k) × Fin 8), ¬ IsWeakBlueDomSet (weakObsGraph k hk) (obsCycleEdges k hk f) S := by
  classical
  -- Helper: any global weak state `S` restricts on every block `i` to a valid local weak function!
  have hlocal_mask : ∀ S : Finset (Fin (5 * k) × Fin 8),
      IsWeakBlueDomSet (weakObsGraph k hk) (obsCycleEdges k hk f) S →
      ∀ i : Fin (5 * k),
      let A : Finset (Fin 8) := univ.filter fun b => (i, b) ∈ S
      localWeakFun (blockVariant k f i) (fun b => decide (b ∈ A)) = true := by
    intro S hS i A
    refine localWeakFun_of_local_prop (blockVariant k f i) A ?_ ?_
    · intro a ha b hb
      have hnotR := hS.2.1 (i, a) (mem_filter.mp ha).2 (i, b) (mem_filter.mp hb).2
      rw [mem_obsCycleEdges_iff] at hnotR
      cases hr : variantRedBool (blockVariant k f i) a b
      · rfl
      · exact absurd (Or.inl ⟨rfl, hr⟩) hnotR
    · intro a ha b hred
      have hRmem : s((i, a), (i, b)) ∈ obsCycleEdges k hk f :=
        (mem_obsCycleEdges_iff k hk f (i, a) (i, b)).mpr (Or.inl ⟨rfl, hred⟩)
      obtain ⟨⟨j, c⟩, hjcS, hadj, hnotR⟩ := hS.2.2 (i, a) (mem_filter.mp ha).2 (i, b) hRmem
      rw [mem_obsCycleEdges_iff] at hnotR
      rcases hadj with ⟨hji, hloc⟩ | ⟨hpb, hEq⟩
      · subst hji
        refine ⟨c, mem_filter.mpr ⟨mem_univ _, hjcS⟩, ?_⟩
        unfold variantBlueBool
        have hnotRed : variantRedBool (blockVariant k f i) b c = false := by
          cases hr : variantRedBool (blockVariant k f i) b c
          · rfl
          · exact absurd (Or.inl ⟨rfl, hr⟩) hnotR
        simp [hloc, hnotRed]
      · exact absurd (Or.inr ⟨hpb, hEq⟩) hnotR
  refine port_packing_no_weak_dom (skelGraph k hk) blockPorts card_blockPorts
    (weakObsGraph k hk) (obsCycleEdges k hk f) (modPacking k)
    (modPacking_indep hk) (modPacking_dist3 hk)
    (obsSeam k hk) (fun i p hp => obsSeam_port hk i hp) (fun i p hp => obsSeam_invol hk i hp)
    (fun i p hp => obsSeam_skel hk i hp)
    (fun i p hp => (mem_obsCycleEdges_iff k hk f _ _).mpr (Or.inr ⟨(mem_blockPorts_iff p).mp hp, rfl⟩))
    (fun i p₁ hp₁ p₂ hp₂ hEq => obsSeam_dist_nbr hk i hp₁ hp₂ hEq) ?_ ?_ ?_
  · -- Blue edges are internal to blocks!
    intro x y hadj hnotR
    rcases hadj with ⟨h1, _⟩ | ⟨hp, hEq⟩
    · exact h1
    · exact absurd ((mem_obsCycleEdges_iff k hk f x y).mpr (Or.inr ⟨hp, hEq⟩)) hnotR
  · -- Ordinary blocks (`i ∉ modPacking k`, hence `blockVariant k f i = 0`) select `≥ 3` ports!
    intro S hS i hi ⟨b, hbS⟩
    let A : Finset (Fin 8) := univ.filter fun c => (i, c) ∈ S
    have hbv0 : blockVariant k f i = 0 := by
      unfold blockVariant
      have hne0 : ¬ (i.1 % 5 = 0) := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
      simp [hne0]
    have hlm := hlocal_mask S hS i
    dsimp only at hlm
    rw [hbv0, ← bool8Fun_eq (fun c => decide (c ∈ A))] at hlm
    have hne : bool8Nonempty (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (2 ∈ A)) (decide (3 ∈ A))
        (decide (4 ∈ A)) (decide (5 ∈ A)) (decide (6 ∈ A)) (decide (7 ∈ A)) = true :=
      bool8Nonempty_of_true (fun c => decide (c ∈ A)) b (decide_eq_true (mem_filter.mpr ⟨mem_univ _, hbS⟩))
    have h3 := ordinary_bool8_three_ports _ _ _ _ _ _ _ _ hne hlm
    rw [bool8PortCount_eq_card] at h3
    convert h3 using 2
    ext p; simp [A]
  · -- Modified blocks (`i ∈ modPacking k`) select `≥ 1` port!
    intro S hS i _ ⟨b, hbS⟩
    let A : Finset (Fin 8) := univ.filter fun c => (i, c) ∈ S
    have hlm := hlocal_mask S hS i
    dsimp only at hlm
    rw [← bool8Fun_eq (fun c => decide (c ∈ A))] at hlm
    have hne : bool8Nonempty (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (2 ∈ A)) (decide (3 ∈ A))
        (decide (4 ∈ A)) (decide (5 ∈ A)) (decide (6 ∈ A)) (decide (7 ∈ A)) = true :=
      bool8Nonempty_of_true (fun c => decide (c ∈ A)) b (decide_eq_true (mem_filter.mpr ⟨mem_univ _, hbS⟩))
    have h1 := modified_bool8_one_port (blockVariant k f i) _ _ _ _ _ _ _ _ hne hlm
    rw [bool8PortCount_eq_card] at h1
    convert h1 using 2
    ext p; simp [A]

/-- **Main Exponential Weak-Domination Obstruction Theorem** (`MANY-HAMILTON-WEAK-OBSTRUCTIONS.md`):
For every `k ≥ 1`, there exists a finite simple 4-regular graph `G` on `V := Fin (5 * k) × Fin 8`
(order `Fintype.card V = 40 * k`) and a family `𝒞` of `7 ^ k` pairwise distinct Hamilton cycles of
`G` such that EVERY `R ∈ 𝒞` admits NO nonempty weakly blue-dominating `R`-independent set in `G`. -/
theorem exists_exp_weak_dom_obstructions (k : ℕ) (hk : 1 ≤ k) :
    ∃ (G : SimpleGraph (Fin (5 * k) × Fin 8)) (𝒞 : Finset (Finset (Sym2 (Fin (5 * k) × Fin 8)))),
      Fintype.card (Fin (5 * k) × Fin 8) = 40 * k ∧
      IsFourRegularSimple G ∧
      𝒞.card = 7 ^ k ∧
      ∀ R ∈ 𝒞, IsHamiltonCycleEdges G R ∧ ∀ S : Finset (Fin (5 * k) × Fin 8), ¬ IsWeakBlueDomSet G R S := by
  classical
  refine ⟨weakObsGraph k hk, univ.image (obsCycleEdges k hk), ?_,
    weakObsGraph_isFourRegular k hk, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  · rw [Finset.card_image_of_injective _ (obsCycleEdges_injective k hk), card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · intro R hR
    rcases mem_image.mp hR with ⟨f, _, rfl⟩
    exact ⟨obsCycleEdges_isHamilton k hk f, obsCycleEdges_no_weak_dom k hk f⟩

end OptimalDensityFamily

end WeakDomination

end Sheehan

import MathProofs.PosetSharedMiddle.ACPP.ListExt
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Fishburn's inequality

[BFT95, Theorem 3.4] (Fishburn): for up-sets `V, W` of a finite poset,
`L(V) L(W) |V ∩ W|! |V ∪ W|! ≤ L(V ∩ W) L(V ∪ W) |V|! |W|!` (`fishburn`), where `L(V)` is the
number of linear extensions of the subposet `V` (`extCount`). [BFT95] use the weaker
`L(V) L(W) ≤ L(V ∪ W) L(V ∩ W)` (`fishburn_weak`), which follows because
`|V|! |W|! ≤ |V ∩ W|! |V ∪ W|!`. Both are proved here for `V, W` that are up-sets of `V ∪ W`,
which includes up-sets of the whole poset.

[BFT95] state the theorem without proof. They cite Fishburn, who first proved it, and a simpler
proof by Brightwell, based on an inequality of Shepp. The proof here approximates linear
extensions by maps into a long chain; it was not compared with those proofs. Let `N_M(Y)`
count the maps `Q → ℕ` that are strictly order-preserving on `Y`, take values below `M` on `Y`
and vanish off `Y` (`strictMaps Y M`).

* The pointwise `⊓` of such a map for `V` and one for `W` is one for `V ∩ W`, and their `⊔` is
  one for `V ∪ W` (`strictMaps_infs_subset`, `strictMaps_sups_subset`). By the four
  functions theorem, in Mathlib's form for set families (`Finset.le_card_infs_mul_card_sups`),
  `N_M(V) N_M(W) ≤ N_M(V ∩ W) N_M(V ∪ W)` for every `M` (`card_strictMaps_mul_le`).
* Counting by the minimal element that takes the least value,
  `L(Y) C(M, |Y|) ≤ N_M(Y) ≤ L(Y) C(M + |Y| - 1, |Y|)` (`extCount_mul_choose_le`,
  `card_strictMaps_le`), so `N_M(Y) ~ L(Y) M^|Y| / |Y|!` as `M → ∞`, and the limit of the
  inequalities for `N_M` is Fishburn's.
-/

namespace PosetSharedMiddle

open Finset Filter Topology
open scoped FinsetFamily

variable {Q : Type*} [PartialOrder Q] [DecidableEq Q] [DecidableLT Q] [Fintype Q]

/-- The maps `Q → ℕ` that are strictly order-preserving on `Y`, take values below `M` on `Y`,
and vanish off `Y`. -/
def strictMaps (Y : Finset Q) (M : ℕ) : Finset (Q → ℕ) :=
  {f ∈ Fintype.piFinset fun q => if q ∈ Y then range M else {0} |
    ∀ a ∈ Y, ∀ b ∈ Y, a < b → f a < f b}

theorem mem_strictMaps {Y : Finset Q} {M : ℕ} {f : Q → ℕ} :
    f ∈ strictMaps Y M ↔ (∀ q ∈ Y, f q < M) ∧ (∀ q ∉ Y, f q = 0) ∧
      ∀ a ∈ Y, ∀ b ∈ Y, a < b → f a < f b := by
  simp only [strictMaps, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨fun q hq => ?_, fun q hq => ?_, hs⟩
    · simpa [hq] using h q
    · simpa [hq] using h q
  · rintro ⟨h1, h2, hs⟩
    refine ⟨fun q => ?_, hs⟩
    split_ifs with hq
    · exact mem_range.2 (h1 q hq)
    · exact mem_singleton.2 (h2 q hq)

theorem strictMaps_empty (M : ℕ) : strictMaps (∅ : Finset Q) M = {0} := by
  ext f
  rw [mem_strictMaps, mem_singleton]
  constructor
  · rintro ⟨-, h, -⟩
    exact funext fun q => h q (by simp)
  · rintro rfl
    simp

/-! ### The four functions step -/

theorem strictMaps_infs_subset (V W : Finset Q) (M : ℕ) :
    strictMaps V M ⊼ strictMaps W M ⊆ strictMaps (V ∩ W) M := by
  intro h hh
  obtain ⟨f, hf, g, hg, rfl⟩ := mem_infs.1 hh
  rw [mem_strictMaps] at hf hg ⊢
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun a ha b hb hab => ?_⟩
  · rw [mem_inter] at hq
    have := hf.1 q hq.1
    simp only [Pi.inf_apply]
    omega
  · rw [mem_inter, not_and_or] at hq
    simp only [Pi.inf_apply]
    rcases hq with hq | hq
    · have := hf.2.1 q hq
      omega
    · have := hg.2.1 q hq
      omega
  · rw [mem_inter] at ha hb
    have h1 := hf.2.2 a ha.1 b hb.1 hab
    have h2 := hg.2.2 a ha.2 b hb.2 hab
    simp only [Pi.inf_apply]
    omega

theorem strictMaps_sups_subset {V W : Finset Q} (hV : ∀ a ∈ V, ∀ b ∈ W, a < b → b ∈ V)
    (hW : ∀ a ∈ W, ∀ b ∈ V, a < b → b ∈ W) (M : ℕ) :
    strictMaps V M ⊻ strictMaps W M ⊆ strictMaps (V ∪ W) M := by
  intro h hh
  obtain ⟨f, hf, g, hg, rfl⟩ := mem_sups.1 hh
  rw [mem_strictMaps] at hf hg ⊢
  obtain ⟨hf1, hf2, hf3⟩ := hf
  obtain ⟨hg1, hg2, hg3⟩ := hg
  -- On `V ∪ W` both maps are below `M`: each is below `M` on its own set, and `0` off it.
  have hM : ∀ q ∈ V ∪ W, f q < M ∧ g q < M := by
    intro q hq
    have hpos : 0 < M := by
      rcases mem_union.1 hq with h | h
      · exact (Nat.zero_le _).trans_lt (hf1 q h)
      · exact (Nat.zero_le _).trans_lt (hg1 q h)
    constructor
    · by_cases h : q ∈ V
      · exact hf1 q h
      · rw [hf2 q h]
        exact hpos
    · by_cases h : q ∈ W
      · exact hg1 q h
      · rw [hg2 q h]
        exact hpos
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun a ha b hb hab => ?_⟩
  · have := hM q hq
    simp only [Pi.sup_apply]
    omega
  · rw [mem_union, not_or] at hq
    simp only [Pi.sup_apply]
    rw [hf2 q hq.1, hg2 q hq.2]
    rfl
  · -- Above an element of `V` (of `W`) in `V ∪ W` lie only elements of `V` (of `W`).
    have hVb : a ∈ V → b ∈ V := fun haV => by
      rcases mem_union.1 hb with h | h
      · exact h
      · exact hV a haV b h hab
    have hWb : a ∈ W → b ∈ W := fun haW => by
      rcases mem_union.1 hb with h | h
      · exact hW a haW b h hab
      · exact h
    simp only [Pi.sup_apply]
    rcases mem_union.1 ha with haV | haW
    · have h1 := hf3 a haV b (hVb haV) hab
      by_cases haW : a ∈ W
      · have h2 := hg3 a haW b (hWb haW) hab
        omega
      · have h2 := hg2 a haW
        omega
    · have h2 := hg3 a haW b (hWb haW) hab
      by_cases haV : a ∈ V
      · have h1 := hf3 a haV b (hVb haV) hab
        omega
      · have h1 := hf2 a haV
        omega

/-- **The four functions step**: `N_M(V) N_M(W) ≤ N_M(V ∩ W) N_M(V ∪ W)` for `V, W` up-sets
of `V ∪ W`. -/
theorem card_strictMaps_mul_le {V W : Finset Q} (hV : ∀ a ∈ V, ∀ b ∈ W, a < b → b ∈ V)
    (hW : ∀ a ∈ W, ∀ b ∈ V, a < b → b ∈ W) (M : ℕ) :
    #(strictMaps V M) * #(strictMaps W M) ≤
      #(strictMaps (V ∩ W) M) * #(strictMaps (V ∪ W) M) :=
  (le_card_infs_mul_card_sups _ _).trans
    (Nat.mul_le_mul (card_le_card (strictMaps_infs_subset V W M))
      (card_le_card (strictMaps_sups_subset hV hW M)))

/-! ### Comparing `N_M(Y)` with `L(Y)` -/

omit [DecidableEq Q] [DecidableLT Q] [Fintype Q] in
theorem sum_range_choose_eq (k M : ℕ) : ∑ v ∈ range M, v.choose k = M.choose (k + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', add_comm]

omit [DecidableEq Q] [DecidableLT Q] [Fintype Q] in
theorem sum_range_multichoose_eq (k M : ℕ) :
    ∑ v ∈ range M, (v + 1).multichoose k = M.multichoose (k + 1) := by
  induction M with
  | zero => simp [Nat.multichoose_zero_succ]
  | succ M ih => rw [sum_range_succ, ih, Nat.multichoose_succ_succ]

omit [DecidableEq Q] [DecidableLT Q] [Fintype Q] in
theorem sum_range_choose_reflect (k M : ℕ) :
    ∑ v ∈ range M, (M - 1 - v).choose k = M.choose (k + 1) :=
  (sum_range_reflect (fun v => v.choose k) M).trans (sum_range_choose_eq k M)

omit [DecidableEq Q] [DecidableLT Q] [Fintype Q] in
theorem sum_range_multichoose_reflect (k M : ℕ) :
    ∑ v ∈ range M, (M - v).multichoose k = M.multichoose (k + 1) := by
  refine Eq.trans ?_ ((sum_range_reflect (fun v => (v + 1).multichoose k) M).trans
    (sum_range_multichoose_eq k M))
  refine sum_congr rfl fun v hv => ?_
  rw [mem_range] at hv
  show _ = (M - 1 - v + 1).multichoose k
  congr 1
  omega

/-- `L(Y) C(M, |Y|) ≤ N_M(Y)`. A minimal element `w`, a value `v < M` for it, and a map for
`Y \ {w}` with values below `M - 1 - v` give a map for `Y` in which `w` alone takes the least
value `v`; distinct choices give distinct maps. -/
theorem extCount_mul_choose_le (Y : Finset Q) (M : ℕ) :
    extCount Y * M.choose #Y ≤ #(strictMaps Y M) := by
  induction Y using Finset.strongInduction generalizing M with
  | H Y ih =>
    rcases Y.eq_empty_or_nonempty with rfl | hY
    · simp [strictMaps_empty]
    have hn : 0 < #Y := card_pos.2 hY
    let φ : (Σ _ : Q, Σ _ : ℕ, Q → ℕ) → Q → ℕ := fun p q =>
      if q = p.1 then p.2.1 else if q ∈ Y then p.2.2 q + p.2.1 + 1 else 0
    calc extCount Y * M.choose #Y
        = ∑ w ∈ minElts Y, ∑ v ∈ range M,
            extCount (Y.erase w) * (M - 1 - v).choose (#Y - 1) := by
          rw [extCount_eq_sum hY, sum_mul]
          refine sum_congr rfl fun w _ => ?_
          rw [← mul_sum, sum_range_choose_reflect]
          congr 2
          omega
      _ ≤ ∑ w ∈ minElts Y, ∑ v ∈ range M, #(strictMaps (Y.erase w) (M - 1 - v)) := by
          refine sum_le_sum fun w hw => sum_le_sum fun v _ => ?_
          have hw' := minElts_subset Y hw
          rw [← card_erase_of_mem hw']
          exact ih _ (erase_ssubset hw') _
      _ = #((minElts Y).sigma fun w => (range M).sigma fun v =>
            strictMaps (Y.erase w) (M - 1 - v)) := by
          rw [card_sigma]
          exact sum_congr rfl fun w _ => (card_sigma _ _).symm
      _ ≤ #(strictMaps Y M) := by
          refine card_le_card_of_injOn φ ?_ ?_
          · rintro ⟨w, v, g⟩ hp
            simp only [mem_coe, mem_sigma, mem_range] at hp ⊢
            obtain ⟨hw, hv, hg⟩ := hp
            rw [mem_strictMaps] at hg ⊢
            obtain ⟨hwY, hwmin⟩ := mem_minElts.1 hw
            obtain ⟨hg1, hg2, hg3⟩ := hg
            refine ⟨fun q hq => ?_, fun q hq => ?_, fun a ha b hb hab => ?_⟩
            · simp only [φ]
              split_ifs with h1
              · exact hv
              · have := hg1 q (mem_erase.2 ⟨h1, hq⟩)
                omega
            · have hqw : q ≠ w := fun h => hq (h ▸ hwY)
              simp [φ, hqw, hq]
            · simp only [φ]
              by_cases haw : a = w
              · subst haw
                have hba : b ≠ a := fun h => lt_irrefl a (h ▸ hab)
                rw [ite_eq_left rfl, ite_eq_right hba, ite_eq_left hb]
                omega
              · by_cases hbw : b = w
                · subst hbw
                  exact absurd hab (hwmin a ha)
                · rw [ite_eq_right haw, ite_eq_left ha, ite_eq_right hbw, ite_eq_left hb]
                  have := hg3 a (mem_erase.2 ⟨haw, ha⟩) b (mem_erase.2 ⟨hbw, hb⟩) hab
                  omega
          · rintro ⟨w, v, g⟩ hp ⟨w', v', g'⟩ hp' heq
            simp only [mem_coe, mem_sigma, mem_range] at hp hp'
            obtain ⟨hw, hv, hg⟩ := hp
            obtain ⟨hw', hv', hg'⟩ := hp'
            have hwY := minElts_subset Y hw
            have hwY' := minElts_subset Y hw'
            have e1 := congrFun heq w
            have e2 := congrFun heq w'
            by_cases hww : w = w'
            · subst hww
              simp only [φ, ite_true] at e1
              subst e1
              have hg0 := (mem_strictMaps.1 hg).2.1
              have hg0' := (mem_strictMaps.1 hg').2.1
              obtain rfl : g = g' := by
                funext q
                by_cases hqw : q = w
                · subst hqw
                  rw [hg0 q (notMem_erase q Y), hg0' q (notMem_erase q Y)]
                · by_cases hqY : q ∈ Y
                  · have e := congrFun heq q
                    simp only [φ, hqw, hqY, ite_true, ite_false] at e
                    omega
                  · rw [hg0 q fun h => hqY (mem_of_mem_erase h),
                      hg0' q fun h => hqY (mem_of_mem_erase h)]
              rfl
            · simp only [φ, hww, Ne.symm hww, hwY, hwY', ite_true, ite_false] at e1 e2
              omega

/-- `N_M(Y) ≤ L(Y) C(M + |Y| - 1, |Y|)` (`Nat.multichoose M |Y|`). A map for `Y` is determined
by a minimal element `w` taking its least value `v`, the value `v`, and the map `f - v` for
`Y \ {w}`. -/
theorem card_strictMaps_le (Y : Finset Q) (M : ℕ) :
    #(strictMaps Y M) ≤ extCount Y * M.multichoose #Y := by
  induction Y using Finset.strongInduction generalizing M with
  | H Y ih =>
    rcases Y.eq_empty_or_nonempty with rfl | hY
    · simp [strictMaps_empty]
    have hn : 0 < #Y := card_pos.2 hY
    have hsub : strictMaps Y M ⊆ (minElts Y).biUnion fun w => (range M).biUnion fun v =>
        (strictMaps (Y.erase w) (M - v)).image fun g q =>
          if q = w then v else if q ∈ Y then g q + v else 0 := by
      intro f hf
      obtain ⟨hf1, hf2, hf3⟩ := mem_strictMaps.1 hf
      obtain ⟨w, hwY, hwle⟩ := Y.exists_min_image f hY
      simp only [mem_biUnion, mem_image, mem_range]
      refine ⟨w, mem_minElts.2 ⟨hwY, fun u hu hlt => ?_⟩, f w, hf1 w hwY,
        fun q => if q ∈ Y.erase w then f q - f w else 0, ?_, ?_⟩
      · exact absurd (hwle u hu) (not_le.2 (hf3 u hu w hwY hlt))
      · rw [mem_strictMaps]
        refine ⟨fun q hq => ?_, fun q hq => by simp [hq], fun a ha b hb hab => ?_⟩
        · have := hf1 q (mem_of_mem_erase hq)
          have := hwle q (mem_of_mem_erase hq)
          simp only [hq, ite_true]
          omega
        · have h1 := hf3 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
          have := hwle a (mem_of_mem_erase ha)
          simp only [ha, hb, ite_true]
          omega
      · funext q
        dsimp only
        by_cases hqw : q = w
        · rw [ite_eq_left hqw, hqw]
        · rw [ite_eq_right hqw]
          by_cases hqY : q ∈ Y
          · have := hwle q hqY
            rw [ite_eq_left hqY, ite_eq_left (mem_erase.2 ⟨hqw, hqY⟩)]
            omega
          · rw [ite_eq_right hqY, hf2 q hqY]
    calc #(strictMaps Y M)
        ≤ ∑ w ∈ minElts Y, ∑ v ∈ range M, #(strictMaps (Y.erase w) (M - v)) := by
          refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun w _ => ?_))
          exact card_biUnion_le.trans (sum_le_sum fun v _ => card_image_le)
      _ ≤ ∑ w ∈ minElts Y, ∑ v ∈ range M,
            extCount (Y.erase w) * (M - v).multichoose (#Y - 1) := by
          refine sum_le_sum fun w hw => sum_le_sum fun v _ => ?_
          have hw' := minElts_subset Y hw
          rw [← card_erase_of_mem hw']
          exact ih _ (erase_ssubset hw') _
      _ = extCount Y * M.multichoose #Y := by
          rw [extCount_eq_sum hY, sum_mul]
          refine sum_congr rfl fun w _ => ?_
          rw [← mul_sum, sum_range_multichoose_reflect]
          congr 2
          omega

/-! ### Fishburn's inequality -/

omit [DecidableEq Q] [DecidableLT Q] [Fintype Q] in
/-- The factorials in Fishburn's inequality: `a! b! ≤ c! d!` if `c ≤ a, b` and
`a + b = c + d`. -/
theorem factorial_mul_factorial_le {a b c d : ℕ} (hca : c ≤ a) (hcb : c ≤ b)
    (h : a + b = c + d) : a.factorial * b.factorial ≤ c.factorial * d.factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hca
  obtain rfl : d = b + k := by omega
  clear h hca
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show c + (k + 1) = c + k + 1 by ring, show b + (k + 1) = b + k + 1 by ring,
      Nat.factorial_succ (c + k), Nat.factorial_succ (b + k)]
    calc (c + k + 1) * (c + k).factorial * b.factorial
        = (c + k + 1) * ((c + k).factorial * b.factorial) := by ring
      _ ≤ (b + k + 1) * (c.factorial * (b + k).factorial) := Nat.mul_le_mul (by omega) ih
      _ = c.factorial * ((b + k + 1) * (b + k).factorial) := by ring

/-- **Fishburn's inequality** ([BFT95, Theorem 3.4]), for `V, W` up-sets of `V ∪ W`:
`L(V) L(W) |V ∩ W|! |V ∪ W|! ≤ L(V ∩ W) L(V ∪ W) |V|! |W|!`. -/
theorem fishburn {V W : Finset Q} (hV : ∀ a ∈ V, ∀ b ∈ W, a < b → b ∈ V)
    (hW : ∀ a ∈ W, ∀ b ∈ V, a < b → b ∈ W) :
    extCount V * extCount W * ((#(V ∩ W)).factorial * (#(V ∪ W)).factorial) ≤
      extCount (V ∩ W) * extCount (V ∪ W) * ((#V).factorial * (#W).factorial) := by
  set a := #V
  set b := #W
  set c := #(V ∩ W)
  set d := #(V ∪ W)
  have hs : a + b = c + d := by
    have := card_union_add_card_inter V W
    omega
  have had : a ≤ d := card_le_card subset_union_left
  have hbd : b ≤ d := card_le_card subset_union_right
  have hcd : c ≤ d := card_le_card (inter_subset_left.trans subset_union_left)
  set p : ℝ := extCount V * extCount W / (a.factorial * b.factorial) with hp
  set q : ℝ := extCount (V ∩ W) * extCount (V ∪ W) / (c.factorial * d.factorial) with hq
  -- For every `N`, with `M = N + d`: `p N^(a+b) ≤ q (N + 2d)^(a+b)`.
  have key : ∀ N : ℕ, p * (N : ℝ) ^ (a + b) ≤ q * ((N : ℝ) + 2 * d) ^ (a + b) := by
    intro N
    have hnat : extCount V * (N + d).choose a * (extCount W * (N + d).choose b) ≤
        extCount (V ∩ W) * (N + d).multichoose c *
          (extCount (V ∪ W) * (N + d).multichoose d) :=
      (Nat.mul_le_mul (extCount_mul_choose_le V _) (extCount_mul_choose_le W _)).trans
        ((card_strictMaps_mul_le hV hW _).trans
          (Nat.mul_le_mul (card_strictMaps_le _ _) (card_strictMaps_le _ _)))
    have hreal : (extCount V : ℝ) * (N + d).choose a * (extCount W * (N + d).choose b) ≤
        extCount (V ∩ W) * (N + d).multichoose c *
          (extCount (V ∪ W) * (N + d).multichoose d) := by
      exact_mod_cast hnat
    have hlow : ∀ r ≤ d, (N : ℝ) ^ r / r.factorial ≤ (N + d).choose r := by
      intro r hr
      refine le_trans ?_ (Nat.pow_le_choose r (N + d))
      gcongr
      exact_mod_cast (by omega : N ≤ N + d + 1 - r)
    have hup : ∀ r ≤ d, ((N + d).multichoose r : ℝ) ≤ ((N : ℝ) + 2 * d) ^ r / r.factorial := by
      intro r hr
      rw [Nat.multichoose_eq]
      refine (Nat.choose_le_pow_div r (N + d + r - 1)).trans ?_
      gcongr
      exact_mod_cast (by omega : N + d + r - 1 ≤ N + 2 * d)
    have e1 : (extCount V : ℝ) ≥ 0 := by positivity
    have e2 : (extCount W : ℝ) ≥ 0 := by positivity
    have e3 : (extCount (V ∩ W) : ℝ) ≥ 0 := by positivity
    have e4 : (extCount (V ∪ W) : ℝ) ≥ 0 := by positivity
    calc p * (N : ℝ) ^ (a + b)
        = extCount V * extCount W *
            ((N : ℝ) ^ a / a.factorial * ((N : ℝ) ^ b / b.factorial)) := by
          rw [hp, pow_add]
          field_simp
      _ ≤ extCount V * extCount W * ((N + d).choose a * (N + d).choose b) := by
          gcongr
          · exact hlow a had
          · exact hlow b hbd
      _ = extCount V * (N + d).choose a * (extCount W * (N + d).choose b) := by ring
      _ ≤ extCount (V ∩ W) * (N + d).multichoose c *
            (extCount (V ∪ W) * (N + d).multichoose d) := hreal
      _ = extCount (V ∩ W) * extCount (V ∪ W) *
            ((N + d).multichoose c * (N + d).multichoose d) := by ring
      _ ≤ extCount (V ∩ W) * extCount (V ∪ W) *
            (((N : ℝ) + 2 * d) ^ c / c.factorial * (((N : ℝ) + 2 * d) ^ d / d.factorial)) := by
          gcongr
          · exact hup c hcd
          · exact hup d le_rfl
      _ = q * ((N : ℝ) + 2 * d) ^ (a + b) := by
          rw [hq, hs, pow_add]
          field_simp
  -- Letting `N → ∞`: `p ≤ q`.
  have hpq : p ≤ q := by
    have ht : Tendsto (fun N : ℕ => p * ((N : ℝ) / (N + 2 * d)) ^ (a + b)) atTop
        (𝓝 (p * 1 ^ (a + b))) :=
      ((tendsto_natCast_div_add_atTop (2 * d : ℝ)).pow (a + b)).const_mul p
    rw [one_pow, mul_one] at ht
    refine le_of_tendsto ht (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpos : (0 : ℝ) < N + 2 * d := by positivity
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hpos _)]
    exact key N
  have hfa : (0 : ℝ) < a.factorial * b.factorial := by positivity
  have hfc : (0 : ℝ) < c.factorial * d.factorial := by positivity
  rw [hp, hq, div_le_div_iff₀ hfa hfc] at hpq
  exact_mod_cast hpq

/-- **Fishburn's inequality, weak form** ([BFT95, §3]), for `V, W` up-sets of `V ∪ W`:
`L(V) L(W) ≤ L(V ∩ W) L(V ∪ W)`. -/
theorem fishburn_weak {V W : Finset Q} (hV : ∀ a ∈ V, ∀ b ∈ W, a < b → b ∈ V)
    (hW : ∀ a ∈ W, ∀ b ∈ V, a < b → b ∈ W) :
    extCount V * extCount W ≤ extCount (V ∩ W) * extCount (V ∪ W) := by
  have hf := factorial_mul_factorial_le (a := #V) (b := #W) (c := #(V ∩ W)) (d := #(V ∪ W))
    (card_le_card inter_subset_left) (card_le_card inter_subset_right)
    (by have := card_union_add_card_inter V W; omega)
  have hpos : 0 < (#(V ∩ W)).factorial * (#(V ∪ W)).factorial := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc extCount V * extCount W * ((#(V ∩ W)).factorial * (#(V ∪ W)).factorial)
      ≤ extCount (V ∩ W) * extCount (V ∪ W) * ((#V).factorial * (#W).factorial) :=
        fishburn hV hW
    _ ≤ extCount (V ∩ W) * extCount (V ∪ W) * ((#(V ∩ W)).factorial * (#(V ∪ W)).factorial) :=
        Nat.mul_le_mul_left _ hf

end PosetSharedMiddle

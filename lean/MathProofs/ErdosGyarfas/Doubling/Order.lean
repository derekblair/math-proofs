import MathProofs.ErdosGyarfas.Doubling.Sound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Cycles as sequences, degenerate orderings and edge counts

Generic facts that turn the ordered-graph bounds of
`MathProofs.ErdosGyarfas.Doubling.Sound` into bounds for arbitrary finite
graphs.

* `cycle_of_seq` and `seq_of_cycle`: a cycle of length `m` (in the sense of
  `EGIdentification.Cycle`) is the same as a sequence `c 0, …, c m` with
  `c m = c 0`, consecutive terms adjacent and `c 0, …, c (m-1)` distinct.
* `degenerate_order`: a `2`-degenerate graph on a finite set has an
  ordering in which every vertex has at most two earlier neighbours.
* `arcs_bound_of_deficit`: if every valid ordered graph on `K` vertices
  without `4`- and `8`-cycles has deficit greater than `D`, then every
  `2`-degenerate graph without `4`- and `8`-cycles on `h ≥ K` vertices has
  at most `4h - 2(D+1)` ordered adjacent pairs, that is at most
  `2h - (D+1)` edges.
-/

namespace EGDoubling

open EGIdentification Finset

universe u

/-! ## Cycles as sequences -/

section Seq

variable {V : Type u} {A : V → V → Prop}

/-- `seg c a k = [c a, c (a+1), …, c (a+k-1)]`. -/
def seg (c : ℕ → V) : ℕ → ℕ → List V
  | _, 0 => []
  | a, k+1 => c a :: seg c (a+1) k

theorem length_seg (c : ℕ → V) : ∀ a k, (seg c a k).length = k
  | _, 0 => rfl
  | a, k+1 => by rw [seg, List.length_cons, length_seg c (a+1) k]

theorem mem_seg (c : ℕ → V) : ∀ a k z, z ∈ seg c a k → ∃ i, a ≤ i ∧ i < a + k ∧ z = c i
  | _, 0, z, h => absurd h List.not_mem_nil
  | a, k+1, z, h => by
    rw [seg, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨a, le_rfl, by omega, h⟩
    · obtain ⟨i, h1, h2, h3⟩ := mem_seg c (a+1) k z h
      exact ⟨i, by omega, by omega, h3⟩

theorem nodup_seg (c : ℕ → V) : ∀ a k,
    (∀ i j, a ≤ i → i < a + k → a ≤ j → j < a + k → c i = c j → i = j) → (seg c a k).Nodup
  | _, 0, _ => List.nodup_nil
  | a, k+1, h => by
    rw [seg]
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_seg c (a+1) k
      (fun i j hi hi' hj hj' => h i j (by omega) (by omega) (by omega) (by omega))⟩
    obtain ⟨i, h1, h2, h3⟩ := mem_seg c (a+1) k _ hm
    have := h a i le_rfl (by omega) (by omega) (by omega) h3
    omega

theorem walk_seg (c : ℕ → V) : ∀ k a, (∀ i, a ≤ i → i ≤ a + k → A (c i) (c (i+1))) →
    Walk A (c a) (seg c (a+1) k) (c (a+k+1))
  | 0, a, h => by
    rw [seg]; exact h a le_rfl (by omega)
  | k+1, a, h => by
    rw [seg]
    refine ⟨h a le_rfl (by omega), ?_⟩
    have := walk_seg c k (a+1) (fun i hi hi' => h i (by omega) (by omega))
    rwa [show a + 1 + k + 1 = a + (k+1) + 1 by omega] at this

/-- A closed sequence of `m ≥ 3` distinct, consecutively adjacent vertices is
a cycle of length `m`. -/
theorem cycle_of_seq {m : ℕ} (hm : 3 ≤ m) (c : ℕ → V) (hadj : ∀ j, j < m → A (c j) (c (j+1)))
    (hclose : c m = c 0) (hinj : ∀ i j, i < m → j < m → c i = c j → i = j) : Cycle A m := by
  refine ⟨hm, c 0, seg c 1 (m-1), ?_, ?_, ?_⟩
  · have := walk_seg (A := A) c (m-1) 0 (fun i _ hi => hadj i (by omega))
    rwa [show 0 + (m-1) + 1 = m by omega, hclose] at this
  · refine List.nodup_cons.2 ⟨fun hmem => ?_, nodup_seg c 1 (m-1)
      (fun i j hi hi' hj hj' h => hinj i j (by omega) (by omega) h)⟩
    obtain ⟨i, h1, h2, h3⟩ := mem_seg c 1 (m-1) _ hmem
    have := hinj 0 i (by omega) (by omega) h3
    omega
  · rw [length_seg]; omega

theorem getD_append_default : ∀ (l : List V) (d : V) (i : ℕ), (l ++ [d]).getD i d = l.getD i d
  | [], d, i => by cases i <;> simp
  | a :: l, d, i => by
    cases i with
    | zero => simp
    | succ i => simpa using getD_append_default l d i

theorem walk_getD : ∀ (xs : List V) (x y : V), Walk A x xs y →
    ∀ i, i ≤ xs.length → A ((x :: (xs ++ [y])).getD i y) ((x :: (xs ++ [y])).getD (i+1) y)
  | [], x, y, h, i, hi => by
    have : i = 0 := by simpa using hi
    subst this
    simp only [List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
    exact h
  | z :: zs, x, y, h, i, hi => by
    rcases i with _ | i
    · simpa using h.1
    · have := walk_getD zs z y h.2 i (by simpa using hi)
      simpa using this

theorem getD_inj {l : List V} (hl : l.Nodup) (d : V) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : l.getD i d = l.getD j d) : i = j := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some, Option.getD_some] at h
  exact (hl.getElem_inj_iff).1 h

/-- A cycle of length `m` as a closed sequence. -/
theorem seq_of_cycle {m : ℕ} (h : Cycle A m) : 3 ≤ m ∧ ∃ c : ℕ → V,
    (∀ j, j < m → A (c j) (c (j+1))) ∧ c m = c 0 ∧
    (∀ i j, i < m → j < m → c i = c j → i = j) := by
  obtain ⟨hm, x, xs, hw, hnd, hlen⟩ := h
  refine ⟨hm, fun j => (x :: xs).getD j x, ?_, ?_, ?_⟩
  · intro j hj
    have := walk_getD xs x x hw j (by omega)
    rwa [← List.cons_append, getD_append_default, getD_append_default] at this
  · show (x :: xs).getD m x = (x :: xs).getD 0 x
    rw [List.getD_cons_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
      Option.getD_none]
  · intro i j hi hj hij
    exact getD_inj hnd x (by simp; omega) (by simp; omega) hij

end Seq

/-! ## Degenerate orderings -/

section Order

open scoped Classical

variable {V : Type u}

/-- Every nonempty subset of `S` has a vertex with at most two neighbours in it. -/
def Degenerate2 (B : V → V → Prop) (S : Finset V) : Prop :=
  ∀ T : Finset V, T ⊆ S → T.Nonempty → ∃ x ∈ T, (T.filter (B x)).card ≤ 2

/-- A `2`-degenerate graph has an ordering with at most two earlier
neighbours per vertex. -/
theorem degenerate_order (B : V → V → Prop) (S : Finset V) (x0 : V)
    (hsymm : ∀ x y, B x y → B y x) (hdeg : Degenerate2 B S) :
    ∀ n (T : Finset V), T ⊆ S → T.card = n →
    ∃ s : ℕ → V, (∀ i, i < n → s i ∈ T) ∧ (∀ i k, i < n → k < n → s i = s k → i = k) ∧
      (∀ k, k < n → ((range k).filter (fun i => B (s i) (s k))).card ≤ 2)
  | 0, _, _, _ => ⟨fun _ => x0, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i _ hi => absurd hi (Nat.not_lt_zero i), fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | n+1, T, hT, hc => by
    obtain ⟨x, hxT, hx⟩ := hdeg T hT (Finset.card_pos.1 (by omega))
    obtain ⟨s', hs1, hs2, hs3⟩ := degenerate_order B S x0 hsymm hdeg n (T.erase x)
      ((Finset.erase_subset x T).trans hT) (by rw [Finset.card_erase_of_mem hxT, hc]; rfl)
    refine ⟨fun i => if i < n then s' i else x, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h : i < n
      · simp only [ite_eq_left h]; exact Finset.mem_of_mem_erase (hs1 i h)
      · simp only [ite_eq_right h]; exact hxT
    · intro i k hi hk hik
      by_cases h1 : i < n <;> by_cases h2 : k < n
      · simp only [ite_eq_left h1, ite_eq_left h2] at hik; exact hs2 i k h1 h2 hik
      · simp only [ite_eq_left h1, ite_eq_right h2] at hik
        exact absurd hik (Finset.ne_of_mem_erase (hs1 i h1))
      · simp only [ite_eq_right h1, ite_eq_left h2] at hik
        exact absurd hik.symm (Finset.ne_of_mem_erase (hs1 k h2))
      · omega
    · intro k hk
      by_cases h : k < n
      · have e : (range k).filter (fun i => B (if i < n then s' i else x)
            (if k < n then s' k else x)) = (range k).filter (fun i => B (s' i) (s' k)) := by
          apply Finset.filter_congr
          intro i hi
          rw [Finset.mem_range] at hi
          rw [ite_eq_left (by omega : i < n), ite_eq_left h]
        rw [e]; exact hs3 k h
      · have hkn : k = n := by omega
        subst hkn
        have e : (range k).filter (fun i => B (if i < k then s' i else x)
            (if k < k then s' k else x)) = (range k).filter (fun i => B (s' i) x) := by
          apply Finset.filter_congr
          intro i hi
          rw [Finset.mem_range] at hi
          rw [ite_eq_left hi, ite_eq_right (Nat.lt_irrefl k)]
        rw [e]
        refine le_trans (Finset.card_le_card_of_injOn s' ?_ ?_) hx
        · intro i hi
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_of_mem_erase (hs1 i hi.1), hsymm _ _ hi.2⟩
        · intro i hi j hj hij
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
          exact hs2 i j hi.1 hj.1 hij

/-- The ordered graph of an ordering `s` of `h` vertices. -/
noncomputable def ordE (B : V → V → Prop) (s : ℕ → V) (h : ℕ) (i k : ℕ) : Bool :=
  decide (i < h ∧ k < h ∧ B (s i) (s k))

theorem ordE_true {B : V → V → Prop} {s : ℕ → V} {h i k : ℕ} :
    ordE B s h i k = true ↔ i < h ∧ k < h ∧ B (s i) (s k) := by
  simp [ordE]

theorem ordE_valid {B : V → V → Prop} {s : ℕ → V} {h : ℕ} (hsymm : ∀ x y, B x y → B y x)
    (hirr : ∀ x, ¬ B x x)
    (hs3 : ∀ k, k < h → ((range k).filter (fun i => B (s i) (s k))).card ≤ 2) :
    Valid (ordE B s h) h := by
  refine ⟨fun x y hx hy => ?_, fun x hx => ?_, fun v hv => ?_⟩
  · rw [Bool.eq_iff_iff, ordE_true, ordE_true]
    exact ⟨fun h1 => ⟨h1.2.1, h1.1, hsymm _ _ h1.2.2⟩, fun h1 => ⟨h1.2.1, h1.1, hsymm _ _ h1.2.2⟩⟩
  · rw [Bool.eq_false_iff]
    intro h1
    exact hirr _ (ordE_true.1 h1).2.2
  · have e : (range v).filter (fun u => ordE B s h u v = true) =
        (range v).filter (fun i => B (s i) (s v)) := by
      apply Finset.filter_congr
      intro i hi
      rw [Finset.mem_range] at hi
      rw [ordE_true]
      exact ⟨fun h1 => h1.2.2, fun h1 => ⟨by omega, hv, h1⟩⟩
    show ((range v).filter (fun u => ordE B s h u v = true)).card ≤ 2
    rw [e]; exact hs3 v hv

/-- Cycles of `Gr E h` map to cycles of `B` along an injective relabelling. -/
theorem cycle_transfer {B : V → V → Prop} {E : ℕ → ℕ → Bool} {s : ℕ → V} {h n : ℕ}
    (hinj : ∀ i k, i < h → k < h → s i = s k → i = k)
    (hE : ∀ i k, Gr E h i k → B (s i) (s k)) (hc : Cycle (Gr E h) n) : Cycle B n := by
  obtain ⟨hm, c, hadj, hclose, hcinj⟩ := seq_of_cycle hc
  refine cycle_of_seq hm (fun j => s (c j)) (fun j hj => hE _ _ (hadj j hj)) ?_ ?_
  · show s (c n) = s (c 0)
    rw [hclose]
  · intro i j hi hj hij
    exact hcinj i j hi hj (hinj _ _ (hadj i hi).1 (hadj j hj).1 hij)

theorem ordE_cfree {B : V → V → Prop} {s : ℕ → V} {h : ℕ}
    (hinj : ∀ i k, i < h → k < h → s i = s k → i = k) (h4 : ¬ Cycle B 4) (h8 : ¬ Cycle B 8) :
    CFree (ordE B s h) h := by
  have hE : ∀ i k, Gr (ordE B s h) h i k → B (s i) (s k) := fun i k hik => (ordE_true.1 hik.2.2).2.2
  exact ⟨fun hc => h4 (cycle_transfer hinj hE hc), fun hc => h8 (cycle_transfer hinj hE hc)⟩

/-! ## Counting -/

/-- The number of ordered pairs `(x, y)` of elements of `S` with `B x y`
(twice the number of edges of a symmetric irreflexive `B` on `S`). -/
noncomputable def arcs (B : V → V → Prop) (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun p => B p.1 p.2)).card

/-- Number of edges of the graph `A` on the vertex roster `xs`. -/
noncomputable def edgeCount (A : V → V → Prop) (xs : List V) : ℕ := arcs A xs.toFinset / 2

theorem arcs_eq_sum (B : V → V → Prop) (S : Finset V) :
    arcs B S = ∑ x ∈ S, (S.filter (B x)).card := by
  unfold arcs
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.card_filter]

theorem pairs_eq {E : ℕ → ℕ → Bool} {h : ℕ} (hv : Valid E h) : ∀ h', h' ≤ h →
    ∑ i ∈ range h', ∑ k ∈ range h', (if E i k = true then 1 else 0) =
      2 * ∑ k ∈ range h', earlier E k
  | 0, _ => by simp
  | h'+1, hh => by
    have ih := pairs_eq hv h' (by omega)
    have e1 : ∀ i, ∑ k ∈ range (h'+1), (if E i k = true then 1 else 0) =
        ∑ k ∈ range h', (if E i k = true then 1 else 0) + (if E i h' = true then 1 else 0) :=
      fun i => Finset.sum_range_succ _ _
    have e2 : ∑ i ∈ range h', (if E i h' = true then 1 else 0) = earlier E h' := by
      rw [earlier, Finset.card_filter]
    have e3 : ∑ k ∈ range h', (if E h' k = true then 1 else 0) = earlier E h' := by
      rw [← e2]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      rw [hv.symm h' k (by omega) (by omega)]
    have e4 : (if E h' h' = true then 1 else 0) = 0 := by
      rw [hv.irrefl h' (by omega)]; rfl
    simp only [e1, Finset.sum_add_distrib, Finset.sum_range_succ, e2, e3, e4, ih]
    omega

theorem deficit_add_earlier {E : ℕ → ℕ → Bool} {h : ℕ} (hv : Valid E h) : ∀ h', h' ≤ h →
    deficit E h' + ∑ k ∈ range h', earlier E k = 2 * h'
  | 0, _ => by simp [deficit]
  | h'+1, hh => by
    have ih := deficit_add_earlier hv h' (by omega)
    have h2 := hv.two h' (by omega)
    rw [Finset.sum_range_succ]
    show deficit E h' + (2 - earlier E h') + _ = _
    omega

/-- The edge bound obtained from a certificate bound on ordered graphs. -/
theorem arcs_bound_of_deficit {K D : ℕ} (hK0 : 0 < K)
    (hb : ∀ E : ℕ → ℕ → Bool, Valid E K → CFree E K → D < deficit E K)
    (B : V → V → Prop) (S : Finset V) (hsymm : ∀ x y, B x y → B y x) (hirr : ∀ x, ¬ B x x)
    (hdeg : Degenerate2 B S) (h4 : ¬ Cycle B 4) (h8 : ¬ Cycle B 8) (hK : K ≤ S.card) :
    arcs B S + 2 * (D + 1) ≤ 4 * S.card := by
  obtain ⟨x0, -⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
  obtain ⟨s, hs1, hs2, hs3⟩ := degenerate_order B S x0 hsymm hdeg S.card S le_rfl rfl
  set h := S.card with hh
  set E := ordE B s h with hE
  have hv : Valid E h := ordE_valid hsymm hirr hs3
  have hcf : CFree E h := ordE_cfree hs2 h4 h8
  have hdefK : D < deficit E K := hb E (hv.mono hK) (hcf.mono hK)
  have hdef : D < deficit E h := lt_of_lt_of_le hdefK (deficit_mono E hK)
  -- `S` is the image of `range h`
  have hinjOn : Set.InjOn s (range h : Set ℕ) := by
    intro i hi k hk hik
    exact hs2 i k (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hik
  have hS : S = (range h).image s := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact hs1 i (Finset.mem_range.1 hi)
    · rw [Finset.card_image_of_injOn hinjOn, Finset.card_range]
  have harcs : arcs B S = ∑ i ∈ range h, ∑ k ∈ range h, (if E i k = true then 1 else 0) := by
    rw [arcs_eq_sum]
    conv_lhs => rw [hS]
    rw [Finset.sum_image hinjOn]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.card_filter, Finset.sum_image hinjOn]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hi' := Finset.mem_range.1 hi
    have hk' := Finset.mem_range.1 hk
    have : (E i k = true) ↔ B (s i) (s k) := by
      rw [hE, ordE_true]
      exact ⟨fun h1 => h1.2.2, fun h1 => ⟨hi', hk', h1⟩⟩
    by_cases hb' : B (s i) (s k)
    · rw [ite_eq_left hb', ite_eq_left (this.2 hb')]
    · rw [ite_eq_right hb', ite_eq_right (fun h1 => hb' (this.1 h1))]
  have hp := pairs_eq hv h le_rfl
  have hd := deficit_add_earlier hv h le_rfl
  omega

end Order

#print axioms cycle_of_seq
#print axioms seq_of_cycle
#print axioms degenerate_order
#print axioms arcs_bound_of_deficit

end EGDoubling

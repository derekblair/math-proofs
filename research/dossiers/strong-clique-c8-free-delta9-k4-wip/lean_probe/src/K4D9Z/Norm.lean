module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import K4D9Z.Root

/-!
K4D9Z.Norm — verbatim port of K4D10Z.Norm (B3 item 2; 2-level individualisation for the K4D9Z 9v base tree; native, Neon review pending).
For a graph `H` and a 9-set `Q` spanning an edge: `v0` = a vertex of maximum `Q`-degree, `v1` = a neighbour of `v0` of maximum
`Q`-degree, cells 0 `{v0}`, 1 `{v1}`, 2 `N0 ∩ N1`, 3 `N0 \ N1 \ {v1}`, 4 `N1 \ N0 \ {v0}`, 5 the rest; list `Q` by
(cell ascending, `Q`-degree descending) (`List.mergeSort`). `exists_norm` gives the labelling `e` with the root pattern
`(d0, k1, k2)` and the degree order `geB` that `K4D9Z.Root` encodes.
-/

@[expose] public section
namespace K4D9Z.Norm
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

/-- a downward-closed subset of ℕ is an initial segment -/
theorem initial {S : Finset ℕ} (hdown : ∀ j ∈ S, ∀ i < j, i ∈ S) (j : ℕ) : j ∈ S ↔ j < S.card := by
  constructor
  · intro hj
    have : Finset.range (j + 1) ⊆ S := fun i hi => by
      rcases Nat.lt_or_ge i j with h | h
      · exact hdown j hj i h
      · have : i = j := by simp at hi; omega
        rw [this]; exact hj
    have := Finset.card_le_card this
    simp at this; omega
  · intro hj
    by_contra hn
    have : S ⊆ Finset.range j := fun k hk => by
      rw [Finset.mem_range]
      by_contra hk'
      rcases Nat.lt_or_ge j k with h | h
      · exact hn (hdown k hk j h)
      · have : k = j := by omega
        exact hn (this ▸ hk)
    have := Finset.card_le_card this
    simp at this; omega

theorem sort_label (Q : Finset V) (hQ : Q.card = 9) (wt : V → ℕ) (v0 : V) :
    ∃ e : ℕ → V, (∀ i < 9, e i ∈ Q) ∧ (∀ i < 9, ∀ j < 9, e i = e j → i = j) ∧ (∀ v ∈ Q, ∃ i < 9, e i = v) ∧
      (∀ i < 9, ∀ j < 9, i < j → wt (e j) ≤ wt (e i)) := by
  let l := Q.toList.mergeSort (fun a b => decide (wt b ≤ wt a))
  have hperm : l.Perm Q.toList := List.mergeSort_perm _ _
  have hsorted : l.Pairwise (fun a b => decide (wt b ≤ wt a)) := List.pairwise_mergeSort
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hlen : l.length = 9 := by rw [hperm.length_eq, Finset.length_toList, hQ]
  have hnd : l.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList Q)
  have hmem : ∀ v, v ∈ l ↔ v ∈ Q := fun v => by rw [hperm.mem_iff, Finset.mem_toList]
  have he_get : ∀ j (hj : j < 9), l.getD j v0 = l[j]'(by omega) := fun j hj => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < l.length by omega), Option.getD_some]
  refine ⟨fun j => l.getD j v0, fun i hi => ?_, fun i hi j hj h => ?_, fun v hv => ?_, fun i hi j hj hij => ?_⟩
  · simp only; rw [he_get i hi, ← hmem]; exact List.getElem_mem _
  · simp only at h; rw [he_get i hi, he_get j hj] at h
    exact (List.Nodup.getElem_inj_iff hnd).1 h
  · obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem ((hmem v).2 hv)
    exact ⟨i, by omega, by simp only; rw [he_get i (by omega)]; exact hiv⟩
  · simp only; rw [he_get i hi, he_get j hj]
    have := List.pairwise_iff_getElem.1 hsorted i j (by omega) (by omega) hij
    simpa using this

theorem prefix_count (Q : Finset V) (e : ℕ → V) (heQ : ∀ i < 9, e i ∈ Q) (heinj : ∀ i < 9, ∀ j < 9, e i = e j → i = j)
    (hesurj : ∀ v ∈ Q, ∃ i < 9, e i = v) (f : V → ℕ) (hmono : ∀ i < 9, ∀ j < 9, i < j → f (e i) ≤ f (e j))
    (m j : ℕ) (hj : j < 9) : f (e j) ≤ m ↔ j < (Q.filter (fun v => f v ≤ m)).card := by
  set S := (Finset.range 9).filter (fun j => f (e j) ≤ m) with hS
  have hSc : S.card = (Q.filter (fun v => f v ≤ m)).card := by
    have : Q.filter (fun v => f v ≤ m) = S.image e := by
      ext v; simp only [Finset.mem_filter, Finset.mem_image, hS, Finset.mem_range]
      constructor
      · rintro ⟨hv, hc⟩; obtain ⟨i, hi, rfl⟩ := hesurj v hv; exact ⟨i, ⟨hi, hc⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hc⟩, rfl⟩; exact ⟨heQ i hi, hc⟩
    rw [this, Finset.card_image_of_injOn]
    intro i hi j hj h
    simp only [hS, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    exact heinj i hi.1 j hj.1 h
  have hdown : ∀ j ∈ S, ∀ i < j, i ∈ S := fun j hj i hij => by
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, le_trans (hmono i (by omega) j hj.1 hij) hj.2⟩
  have := initial hdown j
  simp only [hS, Finset.mem_filter, Finset.mem_range] at this
  rw [← hSc]; constructor
  · intro h; exact this.1 ⟨hj, h⟩
  · intro h; exact (this.2 h).2

/-- the cell of `v` for the pair `(v0, v1)` -/
def cellF (H : SimpleGraph V) [DecidableRel H.Adj] (v0 v1 v : V) : ℕ :=
  if v = v0 then 0 else if v = v1 then 1 else if H.Adj v0 v ∧ H.Adj v1 v then 2
    else if H.Adj v0 v then 3 else if H.Adj v1 v then 4 else 5

section cells
variable (H : SimpleGraph V) [DecidableRel H.Adj] (v0 v1 : V)
theorem cellF_le (v : V) : cellF H v0 v1 v ≤ 5 := by unfold cellF; split_ifs <;> omega
theorem cellF_zero (v : V) : cellF H v0 v1 v = 0 ↔ v = v0 := by
  unfold cellF; by_cases h : v = v0 <;> simp only [h, if_true, if_false] <;> split_ifs <;> simp_all
theorem cellF_one (h01 : v0 ≠ v1) (v : V) : cellF H v0 v1 v = 1 ↔ v = v1 := by
  unfold cellF
  by_cases h : v = v0
  · subst h; simp [h01]
  · by_cases h' : v = v1
    · subst h'; simp [Ne.symm h01]
    · simp only [h, h', if_false]; split_ifs <;> simp
theorem cellF_adj0 (h01 : H.Adj v0 v1) (v : V) : H.Adj v0 v ↔ (cellF H v0 v1 v = 1 ∨ cellF H v0 v1 v = 2 ∨ cellF H v0 v1 v = 3) := by
  unfold cellF
  by_cases h : v = v0
  · subst h; simp
  · by_cases h' : v = v1
    · subst h'; simp [h, h01]
    · simp only [h, h', if_false]
      by_cases a : H.Adj v0 v <;> by_cases b : H.Adj v1 v <;> simp [a, b]
theorem cellF_adj1 (v : V) (hv : 2 ≤ cellF H v0 v1 v) :
    H.Adj v1 v ↔ (cellF H v0 v1 v = 2 ∨ cellF H v0 v1 v = 4) := by
  unfold cellF at hv ⊢
  by_cases h : v = v0
  · simp [h] at hv
  · by_cases h' : v = v1
    · subst h'; simp [h] at hv
    · simp only [h, h', if_false] at hv ⊢
      by_cases a : H.Adj v0 v <;> by_cases b : H.Adj v1 v <;> simp [a, b]
end cells

theorem exists_norm (H : SimpleGraph V) [DecidableRel H.Adj] (Q : Finset V) (hQ : Q.card = 9)
    (hE : ∃ v ∈ Q, ∃ w ∈ Q, H.Adj v w) :
    ∃ (e : ℕ → V) (d0 k1 k2 : ℕ), 1 ≤ d0 ∧ d0 ≤ 8 ∧ k1 + 1 ≤ d0 ∧ k2 + d0 ≤ 8 ∧
      (∀ i < 9, e i ∈ Q) ∧ (∀ i < 9, ∀ j < 9, e i = e j → i = j) ∧ (∀ v ∈ Q, ∃ i < 9, e i = v) ∧
      (∀ j < 9, (H.Adj (e 0) (e j) ↔ (1 ≤ j ∧ j ≤ d0))) ∧
      (∀ j < 9, 2 ≤ j → (H.Adj (e 1) (e j) ↔ inN1 d0 k1 k2 j = true)) ∧
      (∀ i < 9, ∀ j < 9, geB d0 k1 k2 i j = true →
        (Q.filter (H.Adj (e j))).card ≤ (Q.filter (H.Adj (e i))).card) := by
  have hdQ9 : ∀ v, (Q.filter (H.Adj v)).card ≤ 9 := fun v => (Finset.card_filter_le _ _).trans hQ.le
  have hQne : Q.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨v0, hv0Q, hv0max⟩ := Finset.exists_max_image Q (fun v => (Q.filter (H.Adj v)).card) hQne
  have hN0ne : (Q.filter (H.Adj v0)).Nonempty := by
    obtain ⟨v, hv, w, hw, hvw⟩ := hE
    have h1 : 0 < (Q.filter (H.Adj v)).card := Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨hw, hvw⟩⟩
    exact Finset.card_pos.1 (lt_of_lt_of_le h1 (hv0max v hv))
  obtain ⟨v1, hv1N, hv1max⟩ := Finset.exists_max_image (Q.filter (H.Adj v0)) (fun v => (Q.filter (H.Adj v)).card) hN0ne
  have hv1Q : v1 ∈ Q := (Finset.mem_filter.1 hv1N).1
  have h01 : H.Adj v0 v1 := (Finset.mem_filter.1 hv1N).2
  have hne01 : v0 ≠ v1 := H.ne_of_adj h01
  obtain ⟨e, heQ, heinj, hesurj, hord⟩ := sort_label Q hQ
    (fun v => (5 - cellF H v0 v1 v) * 16 + (Q.filter (H.Adj v)).card) v0
  have hcellmono : ∀ i < 9, ∀ j < 9, i < j → cellF H v0 v1 (e i) ≤ cellF H v0 v1 (e j) := fun i hi j hj hij => by
    have := hord i hi j hj hij
    have h1 := hdQ9 (e i); have h2 := hdQ9 (e j); have h3 := cellF_le H v0 v1 (e i); have h4 := cellF_le H v0 v1 (e j)
    omega
  have hpre := prefix_count Q e heQ heinj hesurj (cellF H v0 v1) hcellmono
  have hmono : ∀ m m', m ≤ m' → (Q.filter (fun v => cellF H v0 v1 v ≤ m)).card ≤
      (Q.filter (fun v => cellF H v0 v1 v ≤ m')).card := fun m m' h =>
    Finset.card_le_card (fun v hv => by
      simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, le_trans hv.2 h⟩)
  have hc0 : (Q.filter (fun v => cellF H v0 v1 v ≤ 0)).card = 1 := by
    have : Q.filter (fun v => cellF H v0 v1 v ≤ 0) = {v0} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩; exact (cellF_zero H v0 v1 v).1 (by omega)
      · intro h; rw [h]; exact ⟨hv0Q, by rw [(cellF_zero H v0 v1 v0).2 rfl]⟩
    rw [this, Finset.card_singleton]
  have hc1 : (Q.filter (fun v => cellF H v0 v1 v ≤ 1)).card = 2 := by
    have : Q.filter (fun v => cellF H v0 v1 v ≤ 1) = {v0, v1} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
        · exact Or.inl ((cellF_zero H v0 v1 v).1 h)
        · exact Or.inr ((cellF_one H v0 v1 hne01 v).1 h)
      · rintro (h | h) <;> rw [h]
        · exact ⟨hv0Q, by rw [(cellF_zero H v0 v1 _).2 rfl]; omega⟩
        · exact ⟨hv1Q, by rw [(cellF_one H v0 v1 hne01 _).2 rfl]⟩
    rw [this, Finset.card_pair hne01]
  have hc3 : (Q.filter (fun v => cellF H v0 v1 v ≤ 3)).card = 1 + (Q.filter (H.Adj v0)).card := by
    have : Q.filter (fun v => cellF H v0 v1 v ≤ 3) = insert v0 (Q.filter (H.Adj v0)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hv, h⟩
        by_cases h0 : cellF H v0 v1 v = 0
        · exact Or.inl ((cellF_zero H v0 v1 v).1 h0)
        · exact Or.inr ⟨hv, (cellF_adj0 H v0 v1 h01 v).2 (by omega)⟩
      · rintro (h | ⟨hv, h⟩)
        · rw [h]; exact ⟨hv0Q, by rw [(cellF_zero H v0 v1 _).2 rfl]; omega⟩
        · exact ⟨hv, by rcases (cellF_adj0 H v0 v1 h01 v).1 h with h | h | h <;> omega⟩
    rw [this, Finset.card_insert_of_notMem (fun h => H.loopless.irrefl _ (Finset.mem_filter.1 h).2)]
    omega
  have hc5 : (Q.filter (fun v => cellF H v0 v1 v ≤ 5)).card = 9 := by
    rw [Finset.filter_true_of_mem (fun v _ => cellF_le H v0 v1 v), hQ]
  have hc2 := hmono 1 2 (by omega); have hc23 := hmono 2 3 (by omega)
  have hc34 := hmono 3 4 (by omega); have hc45 := hmono 4 5 (by omega)
  have hd0pos : 1 ≤ (Q.filter (H.Adj v0)).card := Finset.card_pos.2 hN0ne
  have he0 : e 0 = v0 := (cellF_zero H v0 v1 _).1 (by have := (hpre 0 0 (by omega)).2 (by omega); omega)
  have he1 : e 1 = v1 := (cellF_one H v0 v1 hne01 _).1 (by
    have a := (hpre 1 1 (by omega)).2 (by omega); have b := hpre 0 1 (by omega); omega)
  refine ⟨e, (Q.filter (H.Adj v0)).card, (Q.filter (fun v => cellF H v0 v1 v ≤ 2)).card - 2,
    (Q.filter (fun v => cellF H v0 v1 v ≤ 4)).card - (Q.filter (fun v => cellF H v0 v1 v ≤ 3)).card,
    hd0pos, by omega, by omega, by omega, heQ, heinj, hesurj, ?_, ?_, ?_⟩
  · intro j hj
    rw [he0, cellF_adj0 H v0 v1 h01]
    have a := hpre 0 j hj; have b := hpre 3 j hj; have c := (cellF_zero H v0 v1 (e j))
    omega
  · intro j hj h2
    have a := hpre 1 j hj; have b := hpre 2 j hj; have c := hpre 3 j hj; have d := hpre 4 j hj
    rw [he1, cellF_adj1 H v0 v1 _ (by omega)]
    simp only [inN1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · have hcellOf : ∀ i < 9, cellOf (Q.filter (H.Adj v0)).card ((Q.filter (fun v => cellF H v0 v1 v ≤ 2)).card - 2)
        ((Q.filter (fun v => cellF H v0 v1 v ≤ 4)).card - (Q.filter (fun v => cellF H v0 v1 v ≤ 3)).card) i =
        cellF H v0 v1 (e i) := fun i hi => by
      have a := hpre 0 i hi; have b := hpre 1 i hi; have c := hpre 2 i hi; have d := hpre 3 i hi
      have f := hpre 4 i hi; have g5 := cellF_le H v0 v1 (e i)
      simp only [cellOf]
      split_ifs <;> omega
    intro i hi j hj hg
    simp only [geB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    obtain ⟨⟨-, -⟩, (⟨rfl, -⟩ | ⟨hij, hc⟩) | ⟨⟨rfl, h2⟩, hjd⟩⟩ := hg
    · rw [he0]; exact hv0max _ (heQ j hj)
    · rw [hcellOf i hi, hcellOf j hj] at hc
      have := hord i hi j hj hij
      rw [hc] at this; omega
    · rw [he1]
      apply hv1max
      have hj0 : H.Adj v0 (e j) := by
        rw [cellF_adj0 H v0 v1 h01]
        have a := hpre 0 j hj; have b := hpre 3 j hj; have c := (cellF_zero H v0 v1 (e j)); omega
      exact Finset.mem_filter.2 ⟨heQ j hj, hj0⟩

end K4D9Z.Norm
end

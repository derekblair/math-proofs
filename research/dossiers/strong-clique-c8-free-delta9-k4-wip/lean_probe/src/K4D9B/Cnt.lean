module

public import K4D9B.Step

/-!
K4D9B.Cnt — counting glue for the graph-level bank steps (B3 item 6; native, Neon review pending).
`ecnt_eq`: `ecnt n T` is the number of label pairs `i < j < n` with `has T i j`.
`inK_le_ecnt`: a labelled copy `Lab N H Q e T` (`H` the edge-induced graph of `C`) has `|C[Q]| ≤ ecnt N T`.
`inK_le_erase`: `|C[Q]| ≤ |C[Q - v]| + deg_{C[Q]} v`.
`mem_subs`: a strictly increasing list of `< n` labels of length ≤ 3 is in `subs n`.
`nb_len`/`nb_adj`: the neighbour label list of a new vertex `v` against a labelled `Q`.
-/

@[expose] public section
namespace K4D9B.St
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

theorem len_filter_range (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = ((Finset.range n).filter (fun j => f j = true)).card := by
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe, Multiset.coe_card]
  simp

theorem sum_range_list (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

/-- the label pairs counted by `ecnt` -/
def pairsT (n T : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2 ∧ has T p.1 p.2 = true)

theorem ecnt_eq (n T : ℕ) : ecnt n T = (pairsT n T).card := by
  unfold ecnt pairsT
  rw [sum_range_list, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [len_filter_range, Finset.card_filter]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

theorem inK_le_ecnt {N : ℕ} {G : SimpleGraph V} {C : Finset (Sym2 V)} {hCG : ∀ x ∈ C, x ∈ G.edgeSet}
    {Q : Finset V} {e : ℕ → V} {T : ℕ} (hL : Lab N (edgeInducedGraph G C hCG) Q e T) :
    (inK C Q).card ≤ ecnt N T := by
  obtain ⟨-, -, hesurj, hadj⟩ := hL
  rw [ecnt_eq]
  refine le_trans (Finset.card_le_card (s := inK C Q) (t := (pairsT N T).image (fun p => s(e p.1, e p.2))) ?_)
    Finset.card_image_le
  intro z hz
  simp only [inK, Finset.mem_filter] at hz
  obtain ⟨hzC, hzQ⟩ := hz
  revert hzC hzQ
  refine Sym2.ind (fun a b => ?_) z
  intro hzC hzQ
  obtain ⟨i, hi, rfl⟩ := hesurj a (hzQ a (Sym2.mem_mk_left _ _))
  obtain ⟨j, hj, rfl⟩ := hesurj b (hzQ b (Sym2.mem_mk_right _ _))
  have hij : (edgeInducedGraph G C hCG).Adj (e i) (e j) := hzC
  rcases lt_trichotomy i j with h | rfl | h
  · exact Finset.mem_image.2 ⟨(i, j), by simp [pairsT, hi, hj, h, (hadj i hi j hj).1 hij], rfl⟩
  · exact absurd hij (SimpleGraph.irrefl _)
  · exact Finset.mem_image.2 ⟨(j, i), by simp [pairsT, hi, hj, h, (hadj j hj i hi).1 hij.symm], Sym2.eq_swap⟩

theorem inK_le_erase (C : Finset (Sym2 V)) (H : SimpleGraph V) (hH : ∀ a b, H.Adj a b ↔ s(a, b) ∈ C)
    (Q : Finset V) (v : V) [DecidablePred (H.Adj v)] :
    (inK C Q).card ≤ (inK C (Q.erase v)).card + (Q.filter (H.Adj v)).card := by
  refine le_trans (Finset.card_le_card (s := inK C Q)
    (t := inK C (Q.erase v) ∪ (Q.filter (H.Adj v)).image (fun w => s(v, w))) ?_)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _))
  intro z hz
  simp only [inK, Finset.mem_filter] at hz
  obtain ⟨hzC, hzQ⟩ := hz
  by_cases hv : v ∈ z
  · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
    exact Finset.mem_union_right _ (Finset.mem_image.2
      ⟨w, Finset.mem_filter.2 ⟨hzQ w (Sym2.mem_mk_right _ _), (hH v w).2 hzC⟩, rfl⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.2
      ⟨hzC, fun u hu => Finset.mem_erase.2 ⟨fun h => hv (h ▸ hu), hzQ u hu⟩⟩)

theorem mem_subs (n : ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, x < n) → l.length ≤ 3 → l ∈ subs n
  | [], _, _, _ => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
  | [a], _, h, _ =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨a, List.mem_range.2 (h a (by simp)), rfl⟩)))
  | [a, b], hp, h, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hp (by simp)
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, List.mem_range.2 (h a (by simp)),
      List.mem_map.2 ⟨b, List.mem_filter.2 ⟨List.mem_range.2 (h b (by simp)), decide_eq_true hab⟩, rfl⟩⟩))
  | [a, b, c], hp, h, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hp (by simp)
    have hbc : b < c := List.rel_of_pairwise_cons hp.of_cons (by simp)
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨a, List.mem_range.2 (h a (by simp)),
      List.mem_flatMap.2 ⟨b, List.mem_filter.2 ⟨List.mem_range.2 (h b (by simp)), decide_eq_true hab⟩,
        List.mem_map.2 ⟨c, List.mem_filter.2 ⟨List.mem_range.2 (h c (by simp)), decide_eq_true hbc⟩, rfl⟩⟩⟩)
  | _ :: _ :: _ :: _ :: _, _, _, h => by simp at h; omega

theorem nb_mem (n : ℕ) (f : ℕ → Bool) (h3 : ((List.range n).filter f).length ≤ 3) :
    (List.range n).filter f ∈ subs n :=
  mem_subs n _ ((List.pairwise_lt_range).filter _) (fun _ hx => List.mem_range.1 (List.mem_filter.1 hx).1) h3

theorem nb_lt {n : ℕ} {f : ℕ → Bool} : ∀ u ∈ (List.range n).filter f, u < n :=
  fun _ hx => List.mem_range.1 (List.mem_filter.1 hx).1

open Classical in
theorem nb_len {N : ℕ} {H : SimpleGraph V} {Q : Finset V} {e : ℕ → V} {T : ℕ} (hL : Lab N H Q e T) (v : V) :
    ((List.range N).filter (fun i => decide (H.Adj v (e i)))).length = (Q.filter (H.Adj v)).card := by
  obtain ⟨heQ, heinj, hesurj, -⟩ := hL
  rw [len_filter_range]
  have him : Q.filter (H.Adj v) = ((Finset.range N).filter (fun j => decide (H.Adj v (e j)) = true)).image e := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, ha⟩
      obtain ⟨i, hi, rfl⟩ := hesurj w hw
      exact ⟨i, ⟨hi, ha⟩, rfl⟩
    · rintro ⟨i, ⟨hi, ha⟩, rfl⟩
      exact ⟨heQ i hi, ha⟩
  rw [him, Finset.card_image_of_injOn]
  intro a ha b hb hab
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
  exact heinj a ha.1 b hb.1 hab

theorem filter_insert_irrefl (H : SimpleGraph V) (Q : Finset V) (v : V) [DecidablePred (H.Adj v)] :
    (insert v Q).filter (H.Adj v) = Q.filter (H.Adj v) := by
  rw [Finset.filter_insert, if_neg (H.irrefl)]

end K4D9B.St
end

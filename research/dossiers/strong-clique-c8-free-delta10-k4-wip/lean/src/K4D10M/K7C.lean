module

public import K4D10M.K7Path
public import K4D10M.SL

/-!
K4D10M.K7C — the structural steps of Lemma K7C (PROOF_K4D10 §A) as Mathlib theorems (native, Neon review pending).
Setting: K a 7-set, G[K] = K7 − M with |M| ≤ 3 (`Miss3 G K M`).
* `k7c_i`   (i): a vertex outside K with two G-neighbours in K gives a C8 (Hamilton-connectedness, `k7_ham`).
* `k7c_ii`  (ii): with τ(C[K]) ≥ 3 (every ≤ 2-set misses some C-edge of K), a C-edge disjoint from K gives a C8.
* `k7c_iv`  (iv): for a non-adjacent pair u, v of K, C-edges ua, vb leaving K give a C8 (via (i) or u a b v + `k7_p6`).
-/

@[expose] public section
namespace K4D10M.K7
open SimpleGraph

variable {V : Type*} [DecidableEq V] (G C : SimpleGraph V) (K : Finset V) (hK : K.card = 7)

include hK in
theorem k7c_i (M : Finset (Sym2 V)) (hM : Miss3 G K M) (v : V) (hv : v ∉ K) (p q : V) (hp : p ∈ K)
    (hq : q ∈ K) (hpq : p ≠ q) (hvp : G.Adj v p) (hvq : G.Adj v q) : cycleGraph 8 ⊑ G := by
  obtain ⟨v1, v2, v3, v4, v5, m1, m2, m3, m4, m5, hnd, e1, e2, e3, e4, e5, e6⟩ := k7_ham G K hK M hM p q hp hq hpq
  refine c8_list G v p v1 v2 v3 v4 v5 q ?_ hvp e1 e2 e3 e4 e5 e6 hvq.symm
  refine List.nodup_cons.2 ⟨?_, hnd⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> contradiction

include hK in
/-- (i) in counting form: without a C8, a vertex outside K has at most one G-neighbour in K. -/
theorem k7c_i_card [DecidableRel G.Adj] (M : Finset (Sym2 V)) (hM : Miss3 G K M) (hfree : ¬ cycleGraph 8 ⊑ G)
    (v : V) (hv : v ∉ K) : (K.filter (G.Adj v)).card ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h
  rw [Finset.mem_filter] at hp hq
  exact hfree (k7c_i G K hK M hM v hv p q hp.1 hq.1 hpq hp.2 hq.2)

include hK in
theorem k7c_ii [DecidableRel G.Adj] (hsc : SC G C) (M : Finset (Sym2 V)) (hM : Miss3 G K M)
    (hτ : ∀ Z : Finset V, Z.card ≤ 2 → ∃ x ∈ K, ∃ y ∈ K, C.Adj x y ∧ x ∉ Z ∧ y ∉ Z)
    (a b : V) (ha : a ∉ K) (hb : b ∉ K) (hab : C.Adj a b) : cycleGraph 8 ⊑ G := by
  by_contra hfree
  have ca := k7c_i_card G K hK M hM hfree a ha
  have cb := k7c_i_card G K hK M hM hfree b hb
  obtain ⟨x, hx, y, hy, hxy, hxZ, hyZ⟩ := hτ (K.filter (G.Adj a) ∪ K.filter (G.Adj b))
    (le_trans (Finset.card_union_le _ _) (by omega))
  have inZ : ∀ {t w}, (t = a ∨ t = b) → w ∈ K → G.Adj t w → w ∈ K.filter (G.Adj a) ∪ K.filter (G.Adj b) := by
    intro t w ht hw h
    rcases ht with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hw, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, h⟩)
  rcases hsc.2 a b x y hab hxy with h | h | h | h | h | h | h | h
  · exact ha (h ▸ hx)
  · exact ha (h ▸ hy)
  · exact hb (h ▸ hx)
  · exact hb (h ▸ hy)
  · exact hxZ (inZ (Or.inl rfl) hx h)
  · exact hyZ (inZ (Or.inl rfl) hy h)
  · exact hxZ (inZ (Or.inr rfl) hx h)
  · exact hyZ (inZ (Or.inr rfl) hy h)

include hK in
theorem k7c_iv (hsc : SC G C) (M : Finset (Sym2 V)) (hM : Miss3 G K M) (u v : V) (hu : u ∈ K) (hv : v ∈ K)
    (huv : u ≠ v) (hn : ¬ G.Adj u v) (a b : V) (ha : a ∉ K) (hb : b ∉ K) (hua : C.Adj u a) (hvb : C.Adj v b) :
    cycleGraph 8 ⊑ G := by
  rcases hsc.2 u a v b hua hvb with h | h | h | h | h | h | h | h
  · exact absurd h huv
  · exact absurd (h ▸ hu) hb
  · exact absurd (h ▸ hv) ha
  · subst h
    exact k7c_i G K hK M hM a ha u v hu hv huv (hsc.1 hua).symm (hsc.1 hvb).symm
  · exact absurd h hn
  · exact k7c_i G K hK M hM b hb u v hu hv huv h.symm (hsc.1 hvb).symm
  · exact k7c_i G K hK M hM a ha u v hu hv huv (hsc.1 hua).symm h
  · -- u a b v + a 6-vertex v … u path of K
    by_cases hab : a = b
    · subst hab
      exact k7c_i G K hK M hM a ha u v hu hv huv (hsc.1 hua).symm (hsc.1 hvb).symm
    obtain ⟨w1, w2, w3, w4, m1, m2, m3, m4, hnd, e1, e2, e3, e4, e5⟩ := k7_p6 G K hK M hM v u hv hu (Ne.symm huv)
    refine c8_list G a b v w1 w2 w3 w4 u ?_ h (hsc.1 hvb).symm e1 e2 e3 e4 e5 (hsc.1 hua)
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hnd⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first | exact hab rfl | contradiction
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> contradiction

end K4D10M.K7
end

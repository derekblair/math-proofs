module

public import K4D10M.K7C
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
K4D10M.K7Count — Lemma K7C (PROOF_K4D10 §A) in full: |C| ≤ 7(Δ − 3) (native, Neon review pending).
Counting in ordered pairs inside K (no Sym2 beyond the handshake lemma):
2|C| = Σ_K c_K + 2 Σ_K c_out (all C-edges meet K by (ii)); c_K ≤ g_K = 6 − d_N; c_out(x) ≤ Δ − g_K(x); c_out = 0 on
Z = {c_out = 0}; by (iv) every non-adjacent pair of K meets Z, so Σ_{K−Z} d_N ≤ Σ_Z d_N.
-/

@[expose] public section
namespace K4D10M.K7
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
  (K : Finset V)

/-- C-neighbours outside K -/
def cout (x : V) : ℕ := (univ.filter (fun y => y ∉ K ∧ C.Adj x y)).card
def cK (x : V) : ℕ := (K.filter (C.Adj x)).card
def gIn (x : V) : ℕ := (K.filter (G.Adj x)).card
def dN (x : V) : ℕ := (K.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)).card

theorem degC_split (x : V) : C.degree x = cK C K x + cout C K x := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, cK, cout]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext y; simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases hy : y ∈ K <;> simp [hy]
  · rw [Finset.disjoint_left]
    intro y h1 h2
    exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).1

theorem cout_le (hle : C ≤ G) (Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) (x : V) : cout C K x + gIn G K x ≤ Δ := by
  refine le_trans ?_ (hΔ x)
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, cout, gIn, ← Finset.card_union_of_disjoint]
  · apply card_le_card
    intro y hy
    simp only [mem_union, mem_filter, mem_univ, true_and] at hy ⊢
    rcases hy with h | h
    · exact hle h.2
    · exact h.2
  · rw [Finset.disjoint_left]
    intro y h1 h2
    exact (mem_filter.1 h1).2.1 (mem_filter.1 h2).1

theorem cK_le (hle : C ≤ G) (x : V) : cK C K x ≤ gIn G K x :=
  card_le_card (fun y hy => mem_filter.2 ⟨(mem_filter.1 hy).1, hle (mem_filter.1 hy).2⟩)

theorem gK_dN (hK : K.card = 7) (x : V) (hx : x ∈ K) : gIn G K x + dN G K x = 6 := by
  have h1 : K.filter (G.Adj x) ∪ K.filter (fun y => y ≠ x ∧ ¬ G.Adj x y) = K.erase x := by
    ext y; simp only [mem_union, mem_filter, mem_erase]
    constructor
    · rintro (⟨h, a⟩ | ⟨h, n, _⟩)
      · exact ⟨fun e => by subst e; exact G.irrefl a, h⟩
      · exact ⟨n, h⟩
    · rintro ⟨n, h⟩
      by_cases a : G.Adj x y
      · exact Or.inl ⟨h, a⟩
      · exact Or.inr ⟨h, n, a⟩
  have h2 : Disjoint (K.filter (G.Adj x)) (K.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)) := by
    rw [Finset.disjoint_left]; intro y h1 h2; exact (mem_filter.1 h2).2.2 (mem_filter.1 h1).2
  have := Finset.card_union_of_disjoint h2
  rw [h1, Finset.card_erase_of_mem hx, hK] at this
  unfold gIn dN; omega

/-- double counting of the C-edges between K and its complement -/
theorem cross_eq (hin : ∀ v w, v ∉ K → C.Adj v w → w ∈ K) :
    ∑ v ∈ Kᶜ, C.degree v = ∑ x ∈ K, cout C K x := by
  have h1 : ∀ v ∈ Kᶜ, C.degree v = ∑ x ∈ K, if C.Adj v x then 1 else 0 := by
    intro v hv
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, ← Finset.card_filter]
    congr 1; ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨hin v y (mem_compl.1 hv) h, h⟩, fun h => h.2⟩
  have h2 : ∀ x ∈ K, cout C K x = ∑ v ∈ Kᶜ, if C.Adj v x then 1 else 0 := by
    intro x _
    rw [cout, ← Finset.card_filter]
    congr 1; ext y
    simp only [mem_filter, mem_univ, true_and, mem_compl]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- Σ over the non-Z part of d_N is at most Σ over Z, when every non-adjacent pair meets Z -/
theorem dN_split (Z : V → Prop) [DecidablePred Z]
    (hZ : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ G.Adj x y → Z x ∨ Z y) :
    ∑ x ∈ K.filter (fun x => ¬ Z x), dN G K x ≤ ∑ x ∈ K.filter Z, dN G K x := by
  have e : ∀ x, dN G K x = ∑ y ∈ K, if (y ≠ x ∧ ¬ G.Adj x y) then 1 else 0 := fun x => by
    rw [dN, Finset.card_filter]
  simp only [e]
  calc ∑ x ∈ K.filter (fun x => ¬ Z x), ∑ y ∈ K, (if (y ≠ x ∧ ¬ G.Adj x y) then 1 else 0)
      ≤ ∑ x ∈ K.filter (fun x => ¬ Z x), ∑ y ∈ K.filter Z, (if (y ≠ x ∧ ¬ G.Adj x y) then 1 else 0) := by
        apply Finset.sum_le_sum; intro x hx
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum; intro y hy
        obtain ⟨hxK, hxZ⟩ := mem_filter.1 hx
        by_cases h : y ≠ x ∧ ¬ G.Adj x y
        · have : Z y := (hZ x hxK y hy (Ne.symm h.1) h.2).resolve_left hxZ
          simp [h, this]
        · simp [h]
    _ = ∑ y ∈ K.filter Z, ∑ x ∈ K.filter (fun x => ¬ Z x), (if (x ≠ y ∧ ¬ G.Adj y x) then 1 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro x _
        have hiff : (y ≠ x ∧ ¬ G.Adj x y) ↔ (x ≠ y ∧ ¬ G.Adj y x) :=
          ⟨fun h => ⟨Ne.symm h.1, fun e => h.2 e.symm⟩, fun h => ⟨Ne.symm h.1, fun e => h.2 e.symm⟩⟩
        simp only [hiff]
    _ ≤ ∑ y ∈ K.filter Z, ∑ x ∈ K, (if (x ≠ y ∧ ¬ G.Adj y x) then 1 else 0) := by
        apply Finset.sum_le_sum; intro y _
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- **Lemma K7C** (PROOF_K4D10 §A): C8-free G with Δ(G) ≤ Δ (Δ ≥ 6), C a strong clique, K a 7-set with G[K] = K7 − M,
|M| ≤ 3, τ(C[K]) ≥ 3. Then |C| ≤ 7(Δ − 3). -/
theorem k7c (hsc : SC G C) (hfree : ¬ cycleGraph 8 ⊑ G) (Δ : ℕ) (h6 : 6 ≤ Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hK : K.card = 7) (M : Finset (Sym2 V)) (hM : Miss3 G K M)
    (hτ : ∀ Z : Finset V, Z.card ≤ 2 → ∃ x ∈ K, ∃ y ∈ K, C.Adj x y ∧ x ∉ Z ∧ y ∉ Z) :
    C.edgeFinset.card ≤ 7 * (Δ - 3) := by
  have hle := hsc.1
  -- (ii): every C-edge meets K
  have hin : ∀ v w, v ∉ K → C.Adj v w → w ∈ K := by
    intro v w hv h
    by_contra hw
    exact hfree (k7c_ii G C K hK hsc M hM hτ v w hv hw h)
  -- (iv): non-adjacent pairs of K meet Z = {cout = 0}
  have hZ : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ G.Adj x y → cout C K x = 0 ∨ cout C K y = 0 := by
    intro x hx y hy hxy hn
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h.1)
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h.2)
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact hfree (k7c_iv G C K hK hsc M hM x y hx hy hxy hn a b ha.1 hb.1 ha.2 hb.2)
  -- handshake
  have hs := sum_degrees_eq_twice_card_edges C
  rw [← Finset.sum_add_sum_compl K, cross_eq C K hin, Finset.sum_congr rfl (fun x _ => degC_split C K x),
    Finset.sum_add_distrib] at hs
  -- A = K − Z
  set A := K.filter (fun x => ¬ cout C K x = 0)
  have hcA : ∑ x ∈ K, cout C K x = ∑ x ∈ A, cout C K x := by
    rw [← Finset.sum_filter_add_sum_filter_not K (fun x => cout C K x = 0)]
    rw [Finset.sum_eq_zero (fun x hx => (mem_filter.1 hx).2), zero_add]
  have hD := Finset.sum_filter_add_sum_filter_not K (fun x => cout C K x = 0) (dN G K)
  have hsplit := dN_split G K (fun x => cout C K x = 0) hZ
  have hgd : ∑ x ∈ K, (gIn G K x + dN G K x) = 42 := by
    rw [Finset.sum_congr rfl (fun x hx => gK_dN G K hK x hx)]; simp [hK]
  rw [Finset.sum_add_distrib] at hgd
  have hck : ∑ x ∈ K, cK C K x ≤ ∑ x ∈ K, gIn G K x := Finset.sum_le_sum (fun x _ => cK_le G C K hle x)
  -- per-vertex: cout x ≤ (Δ − 6) + dN x
  set t := Δ - 6 with ht
  have hco : ∑ x ∈ A, cout C K x ≤ ∑ x ∈ A, (t + dN G K x) := by
    apply Finset.sum_le_sum; intro x hx
    have := cout_le G C K hle Δ hΔ x
    have := gK_dN G K hK x (mem_filter.1 hx).1
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hco
  have hA : A.card ≤ 7 := hK ▸ Finset.card_filter_le _ _
  have hAt : A.card * t ≤ 7 * t := Nat.mul_le_mul_right t hA
  have : 7 * (Δ - 3) = 7 * t + 21 := by omega
  have hfc : ∑ x ∈ A, dN G K x = ∑ x ∈ K.filter (fun x => ¬ cout C K x = 0), dN G K x := rfl
  rw [this]
  omega

end K4D10M.K7
end

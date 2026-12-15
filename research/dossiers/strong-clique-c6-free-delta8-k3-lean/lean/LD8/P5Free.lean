/-
  `LD8/P5Free.lean`: General `P₅`-free edge bound and `C₆`-free neighborhood corollary
  (`PROOF_1C_D8.md` §2.1, Lemma C2): `exP5`, `exP5_superadditive`, `le_exP5_of_ge_five`,
  `p5free_card_edges_le`, `c6free_neighbor_p5free`, `c6free_neighbor_edges_le` (`MINOR-3`).
-/

import LD8.P5FreeConn

namespace LD8

open scoped Classical
open SimpleGraph LD3

/-- Exact extremal edge number for `P₅`-free graphs: `6 * ⌊d / 4⌋ + (d mod 4).choose 2`. -/
def exP5 (d : ℕ) : ℕ :=
  6 * (d / 4) + (d % 4).choose 2

private lemma exP5_four_mul_add (q k : ℕ) : exP5 (4 * q + k) = 6 * q + exP5 k := by
  unfold exP5
  rw [Nat.mul_add_div (by omega : 0 < 4), Nat.mul_add_mod]
  omega

lemma exP5_superadditive (a b : ℕ) : exP5 a + exP5 b ≤ exP5 (a + b) := by
  have ha : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
  have hb : b = 4 * (b / 4) + b % 4 := (Nat.div_add_mod b 4).symm
  have hab : a + b = 4 * (a / 4 + b / 4) + (a % 4 + b % 4) := by omega
  conv_lhs => rw [ha, hb, exP5_four_mul_add, exP5_four_mul_add]
  conv_rhs => rw [hab, exP5_four_mul_add]
  set r₁ := a % 4
  set r₂ := b % 4
  suffices h : exP5 r₁ + exP5 r₂ ≤ exP5 (r₁ + r₂) by omega
  rcases (by omega : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 ∨ r₁ = 3) with h1 | h1 | h1 | h1 <;>
  rcases (by omega : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3) with h2 | h2 | h2 | h2 <;>
  · rw [h1, h2]; decide

lemma le_exP5_of_ge_five {m : ℕ} (hm : 5 ≤ m) : m ≤ exP5 m := by
  have hm_eq : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
  have hq : 1 ≤ m / 4 := by omega
  conv_rhs => rw [hm_eq, exP5_four_mul_add]
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
  · rw [h]
    have hval : exP5 0 = 0 ∧ exP5 1 = 0 ∧ exP5 2 = 1 ∧ exP5 3 = 3 := by decide
    omega

private lemma card_edgeFinset_eq_sum_components {W : Type*} [Fintype W] (G₀ : SimpleGraph W) :
    G₀.edgeFinset.card =
      ∑ c : G₀.ConnectedComponent, (G₀.induce c.supp).edgeFinset.card := by
  let Ec : G₀.ConnectedComponent → Finset (Sym2 W) := fun c =>
    G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ c.supp
  have hE_eq : G₀.edgeFinset = Finset.univ.biUnion Ec := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Ec, Finset.mem_filter]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : G₀.Adj x y := G₀.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
        refine ⟨G₀.connectedComponentMk x, he, fun v hv => ?_⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · rfl
        · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
    · rintro ⟨_, he, _⟩
      exact he
  have hEc_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset G₀.ConnectedComponent)) Ec := by
    intro c₁ _ c₂ _ hne
    change Disjoint (Ec c₁) (Ec c₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Ec, Finset.mem_filter] at he₁ he₂
    induction e using Sym2.ind with
    | _ x y =>
      exact hne (ConnectedComponent.eq_of_common_vertex
        (he₁.2 x (Sym2.mem_mk_left x y)) (he₂.2 x (Sym2.mem_mk_left x y)))
  rw [hE_eq, Finset.card_biUnion hEc_disj]
  refine Finset.sum_congr rfl fun c _ => ?_
  symm
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G₀.Adj x.1 y.1 := by
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using he
      simp only [Ec, Finset.mem_filter, Sym2.map_mk, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      refine ⟨hadj, fun v hv => ?_⟩
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact x.2
      · exact y.2
  · intro _ _ _ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    simp only [Ec, Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G₀.Adj x y := G₀.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he.1)
      refine ⟨s(⟨x, he.2 x (Sym2.mem_mk_left x y)⟩, ⟨y, he.2 y (Sym2.mem_mk_right x y)⟩),
        ?_, by simp⟩
      simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using hadj

private lemma sum_exP5_le_exP5_sum {α : Type*} [DecidableEq α] (s : Finset α) (t : α → ℕ) :
    ∑ x ∈ s, exP5 (t x) ≤ exP5 (∑ x ∈ s, t x) := by
  induction s using Finset.induction with
  | empty => simp [exP5]
  | @insert a s ha ih =>
    have hsum : ∑ x ∈ insert a s, t x = t a + ∑ x ∈ s, t x := Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha]
    exact (Nat.add_le_add_left ih _).trans (exP5_superadditive (t a) (∑ x ∈ s, t x))

/-- **Lemma C2 (`PROOF_1C_D8.md` §2.1):** Every `P₅`-free finite simple graph `G₀` on `d` vertices
    satisfies `|E(G₀)| ≤ exP5 d`. -/
theorem p5free_card_edges_le {W : Type*} [Fintype W] (G₀ : SimpleGraph W) (hP5 : IsP5Free G₀) :
    G₀.edgeFinset.card ≤ exP5 (Fintype.card W) := by
  rw [card_edgeFinset_eq_sum_components]
  have hcomp_le : ∀ c : G₀.ConnectedComponent,
      (G₀.induce c.supp).edgeFinset.card ≤ exP5 c.supp.ncard := by
    intro c
    have hc_card : Fintype.card c.supp = c.supp.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    by_cases h5 : 5 ≤ Fintype.card c.supp
    · have hconn : (G₀.induce c.supp).Connected := (c.maximal_connected_induce_supp).1
      have hc_p5 : IsP5Free (G₀.induce c.supp) := by
        rintro ⟨u₀, u₁, u₂, u₃, u₄, hnd, e01, e12, e23, e34⟩
        apply hP5
        refine ⟨u₀.1, u₁.1, u₂.1, u₃.1, u₄.1, hnd.map Subtype.val_injective,
          e01, e12, e23, e34⟩
      have h1 := conn_p5free_edges_le_card hconn hc_p5 h5
      have h2 := le_exP5_of_ge_five h5
      rw [← hc_card]
      exact h1.trans h2
    · have hk2 : (G₀.induce c.supp).edgeFinset.card ≤ (Fintype.card c.supp).choose 2 :=
        SimpleGraph.card_edgeFinset_le_card_choose_two
      have hle_ex : (Fintype.card c.supp).choose 2 ≤ exP5 (Fintype.card c.supp) := by
        rcases (by omega : Fintype.card c.supp = 0 ∨ Fintype.card c.supp = 1 ∨
            Fintype.card c.supp = 2 ∨ Fintype.card c.supp = 3 ∨ Fintype.card c.supp = 4) with
          h | h | h | h | h <;> · rw [h]; decide
      rw [← hc_card]
      exact hk2.trans hle_ex
  have hsum_ncard : (∑ c : G₀.ConnectedComponent, c.supp.ncard) = Fintype.card W := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := G₀.connectedComponentMk) (s := (Finset.univ : Finset W))
      (t := (Finset.univ : Finset G₀.ConnectedComponent)) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at hfib
    rw [hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have heq : Fintype.card c.supp =
        Fintype.card (Finset.univ.filter fun w => G₀.connectedComponentMk w = c) :=
      Fintype.card_congr
        { toFun := fun w => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
          invFun := fun w => ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_coe] at heq
    exact (by simpa using heq)
  calc
    ∑ c : G₀.ConnectedComponent, (G₀.induce c.supp).edgeFinset.card
        ≤ ∑ c : G₀.ConnectedComponent, exP5 c.supp.ncard :=
      Finset.sum_le_sum fun c _ => hcomp_le c
    _ ≤ exP5 (∑ c : G₀.ConnectedComponent, c.supp.ncard) := sum_exP5_le_exP5_sum _ _
    _ = exP5 (Fintype.card W) := by rw [hsum_ncard]

/-- In any `C₆`-free graph `F`, the neighborhood `F.induce (F.neighborFinset v : Set W)` is `P₅`-free. -/
theorem c6free_neighbor_p5free {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hC6 : IsC6Free F) (v : W) :
    IsP5Free (F.induce (F.neighborFinset v : Set W)) := by
  rintro ⟨u₀, u₁, u₂, u₃, u₄, hnd, e01, e12, e23, e34⟩
  have hmem : ∀ x : (F.neighborFinset v : Set W), F.Adj v x.1 := fun x =>
    (F.mem_neighborFinset v x.1).mp x.2
  have hne : ∀ x : (F.neighborFinset v : Set W), v ≠ x.1 := fun x => F.ne_of_adj (hmem x)
  have hnd6 : [v, u₀.1, u₁.1, u₂.1, u₃.1, u₄.1].Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd.map Subtype.val_injective⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hne u₀, hne u₁, hne u₂, hne u₃, hne u₄⟩
  have hchain : [v, u₀.1, u₁.1, u₂.1, u₃.1, u₄.1].IsChain F.Adj := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hmem u₀, e01, e12, e23, e34⟩
  have hclose : F.Adj
      ([v, u₀.1, u₁.1, u₂.1, u₃.1, u₄.1].getLast (by simp))
      ([v, u₀.1, u₁.1, u₂.1, u₃.1, u₄.1].head (by simp)) := by
    simpa using (hmem u₄).symm
  exact hC6 (CCKP43.list_to_isCycle [v, u₀.1, u₁.1, u₂.1, u₃.1, u₄.1] (by simp) hnd6 hchain hclose)

/-- Corollary of Lemma C2: `|E(F[N_F(v)])| ≤ exP5 (F.degree v)` for `C₆`-free `F`. -/
theorem c6free_neighbor_edges_le {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hC6 : IsC6Free F) (v : W) :
    (F.induce (F.neighborFinset v : Set W)).edgeFinset.card ≤ exP5 (F.degree v) := by
  have h := p5free_card_edges_le (F.induce (F.neighborFinset v : Set W))
    (c6free_neighbor_p5free F hC6 v)
  have hcard : Fintype.card (F.neighborFinset v : Set W) = F.degree v := by
    have hcoe : Fintype.card (F.neighborFinset v : Set W) = (F.neighborFinset v).card :=
      Fintype.card_coe (F.neighborFinset v)
    rw [hcoe, SimpleGraph.card_neighborFinset_eq_degree]
  rwa [hcard] at h

end LD8

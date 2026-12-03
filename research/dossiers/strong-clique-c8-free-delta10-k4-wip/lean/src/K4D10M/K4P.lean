module

public import K4D10M.SL
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
K4D10M.K4P — Lemma K4P and K4P′ of PROOF §M (native, Neon review pending).
K4P: K = {k0..k3} a K4, v adjacent to none of K, R_i ⊆ N(k_i) ∩ N(v), |R_i| ≥ 3, Σ|R_i| > |N(v)| ⇒ C8.
K4P′: k0 ~ v, x, y, z the other three (≁ v), R_x, R_y, R_z ⊆ N(·) ∩ N(v) − {k0}, |R_x| ≥ 3, |R_z| ≥ 3,
|R_y| + |R_z| > |N(v)| ⇒ C8.
-/

@[expose] public section
namespace K4D10M
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V]

theorem exists_ne2 (s : Finset V) (hs : 2 < s.card) (a c : V) : ∃ b ∈ s, b ≠ a ∧ b ≠ c := by
  have h1 : 1 < (s.erase a).card := by have := Finset.pred_card_le_card_erase (s := s) (a := a); omega
  have h2 : 0 < ((s.erase a).erase c).card := by
    have := Finset.pred_card_le_card_erase (s := s.erase a) (a := c); omega
  obtain ⟨b, hb⟩ := Finset.card_pos.1 h2
  exact ⟨b, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb), Finset.ne_of_mem_erase
    (Finset.mem_of_mem_erase hb), Finset.ne_of_mem_erase hb⟩

theorem succ_ne : ∀ j : Fin 4, j + 1 ≠ j := by decide

theorem other_two : ∀ y z : Fin 4, y ≠ z → ∃ x w : Fin 4, x ≠ y ∧ x ≠ z ∧ w ≠ y ∧ w ≠ z ∧ x ≠ w := by decide

theorem k4p (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype V] (k : Fin 4 → V)
    (hk : ∀ i j, i ≠ j → G.Adj (k i) (k j)) (v : V) (hv : ∀ i, ¬ G.Adj v (k i)) (R : Fin 4 → Finset V)
    (hR : ∀ i, ∀ r ∈ R i, G.Adj (k i) r ∧ G.Adj v r) (h3 : ∀ i, 3 ≤ (R i).card)
    (hsum : (G.neighborFinset v).card < ∑ i, (R i).card) : cycleGraph 8 ⊑ G := by
  -- pigeonhole: two of the R_i meet
  have hmeet : ∃ y z : Fin 4, y ≠ z ∧ ∃ c, c ∈ R y ∧ c ∈ R z := by
    by_contra hc
    push Not at hc
    have hdis : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ j ∈ (Finset.univ : Finset (Fin 4)), i ≠ j →
        Disjoint (R i) (R j) := fun i _ j _ hij =>
      Finset.disjoint_left.2 (fun c hci hcj => hc i j hij c hci hcj)
    have hcard := Finset.card_biUnion hdis
    have hsub : (Finset.univ : Finset (Fin 4)).biUnion R ⊆ G.neighborFinset v := by
      intro r hr
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hr
      exact (mem_neighborFinset G v r).2 (hR i r hi).2
    have := Finset.card_le_card hsub
    omega
  obtain ⟨y, z, hyz, c, hcy, hcz⟩ := hmeet
  obtain ⟨x, w, hxy, hxz, hwy, hwz, hxw⟩ := other_two y z hyz
  obtain ⟨a, ha, hac, -⟩ := exists_ne2 (R x) (by have := h3 x; omega) c c
  obtain ⟨b, hb, hba, hbc⟩ := exists_ne2 (R w) (by have := h3 w; omega) a c
  have rv : ∀ {i r}, r ∈ R i → r ≠ v := fun {i r} h e => G.loopless.irrefl v (by simpa [e] using (hR i r h).2)
  have rk : ∀ {i r} (j : Fin 4), r ∈ R i → r ≠ k j := fun {i r} j h e => hv j (e ▸ (hR i r h).2)
  have vk : ∀ j : Fin 4, v ≠ k j := by
    intro j e
    obtain ⟨j', hj'⟩ : ∃ j' : Fin 4, j' ≠ j := ⟨j + 1, succ_ne j⟩
    exact hv j' (e ▸ hk j j' hj'.symm)
  have kk : ∀ i j : Fin 4, i ≠ j → k i ≠ k j := fun i j h => G.ne_of_adj (hk i j h)
  have a1 := rv ha; have a2 := rv hb; have a3 := rv hcy
  have b1 := rk x ha; have b2 := rk y ha; have b3 := rk z ha; have b4 := rk w ha
  have c1 := rk x hb; have c2 := rk y hb; have c3 := rk z hb; have c4 := rk w hb
  have d1 := rk x hcy; have d2 := rk y hcy; have d3 := rk z hcy; have d4 := rk w hcy
  have v1 := vk x; have v2 := vk y; have v3 := vk z; have v4 := vk w
  have k1 := kk x y hxy; have k2 := kk x z hxz; have k3 := kk x w hxw; have k4 := kk y z hyz
  have k5 := kk y w (Ne.symm hwy); have k6 := kk z w (Ne.symm hwz)
  -- v a x y c z w b v
  refine c8_list G v a (k x) (k y) c (k z) (k w) b ?_ (hR x a ha).2 (hR x a ha).1.symm (hk x y hxy)
    (hR y c hcy).1 (hR z c hcz).1.symm (hk z w (Ne.symm hwz)) (hR w b hb).1 (hR w b hb).2.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    List.mem_singleton, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
  first | assumption | exact Ne.symm ‹_›

theorem k4p' (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype V] (k0 x y z v : V)
    (h0x : G.Adj k0 x) (h0y : G.Adj k0 y) (h0z : G.Adj k0 z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz : G.Adj y z) (hv0 : G.Adj v k0) (hvx : ¬ G.Adj v x) (hvy : ¬ G.Adj v y) (hvz : ¬ G.Adj v z)
    (Rx Ry Rz : Finset V) (hRx : ∀ r ∈ Rx, G.Adj x r ∧ G.Adj v r ∧ r ≠ k0)
    (hRy : ∀ r ∈ Ry, G.Adj y r ∧ G.Adj v r ∧ r ≠ k0) (hRz : ∀ r ∈ Rz, G.Adj z r ∧ G.Adj v r ∧ r ≠ k0)
    (h3x : 3 ≤ Rx.card) (h3z : 3 ≤ Rz.card) (hsum : (G.neighborFinset v).card < Ry.card + Rz.card) :
    cycleGraph 8 ⊑ G := by
  have hmeet : (Ry ∩ Rz).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have hu := Finset.card_union_add_card_inter Ry Rz
    rw [hc, Finset.card_empty] at hu
    have hsub : Ry ∪ Rz ⊆ G.neighborFinset v := by
      intro r hr
      rcases Finset.mem_union.1 hr with h | h
      · exact (mem_neighborFinset G v r).2 (hRy r h).2.1
      · exact (mem_neighborFinset G v r).2 (hRz r h).2.1
    have := Finset.card_le_card hsub
    omega
  obtain ⟨c, hc⟩ := hmeet
  have hcy := (Finset.mem_inter.1 hc).1; have hcz := (Finset.mem_inter.1 hc).2
  obtain ⟨b, hb, -, hbc⟩ := exists_ne2 Rz (by omega) c c
  obtain ⟨a, ha, hab, hac⟩ := exists_ne2 Rx (by omega) b c
  have rv : ∀ {r}, G.Adj v r → r ≠ v := fun h e => G.loopless.irrefl v (by simpa [e] using h)
  have rnot : ∀ {r t}, G.Adj v r → ¬ G.Adj v t → r ≠ t := fun h ht e => ht (e ▸ h)
  have Ax := hRx a ha; have Bz := hRz b hb; have Cy := hRy c hcy; have Cz := hRz c hcz
  have e1 := rv Ax.2.1; have e2 := rv Bz.2.1; have e3 := rv Cy.2.1
  have f1 := rnot Ax.2.1 hvx; have f2 := rnot Ax.2.1 hvy; have f3 := rnot Ax.2.1 hvz
  have g1 := rnot Bz.2.1 hvx; have g2 := rnot Bz.2.1 hvy; have g3 := rnot Bz.2.1 hvz
  have i1 := rnot Cy.2.1 hvx; have i2 := rnot Cy.2.1 hvy; have i3 := rnot Cy.2.1 hvz
  have j1 := Ax.2.2; have j2 := Bz.2.2; have j3 := Cy.2.2
  have v0 := G.ne_of_adj hv0
  have vx : v ≠ x := fun e => hvy (e ▸ hxy)
  have vy : v ≠ y := fun e => hvx (e ▸ hxy.symm)
  have vz : v ≠ z := fun e => hvx (e ▸ hxz.symm)
  have q1 := G.ne_of_adj h0x; have q2 := G.ne_of_adj h0y; have q3 := G.ne_of_adj h0z
  have q4 := G.ne_of_adj hxy; have q5 := G.ne_of_adj hxz; have q6 := G.ne_of_adj hyz
  -- v a x k0 y c z b v
  refine c8_list G v a x k0 y c z b ?_ Ax.2.1 Ax.1.symm h0x.symm h0y Cy.1 Cz.1.symm Bz.1 Bz.2.1.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    List.mem_singleton, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
  first | assumption | exact Ne.symm ‹_›

end K4D10M
end

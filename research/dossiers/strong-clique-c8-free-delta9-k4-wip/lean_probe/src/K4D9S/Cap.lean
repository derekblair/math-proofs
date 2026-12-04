module

public import K4D10M.K4P

/-!
  `K4D9S.Cap`: Lemma K4PCap (DESIGN_NU 1.3.5, Erratum E4) in graph form, with the pigeonhole taken inside an arbitrary set
  `N ⊆ N(v)` (at the cell level `N = N(v) \ U`, of size ≤ capU(v)) instead of the full neighbourhood (native, Neon review
  pending).
  * `k4pN`: K4 `k0..k3`, `v` adjacent to none of them, `R_i ⊆ N(k_i) ∩ N`, `|R_i| ≥ 3`, `|N| < Σ |R_i|` ⇒ C8.
  * `k3pN`: K4 `{k0, x, y, z}`, `v ≠ k0` adjacent to none of `x, y, z`, `k0 ∉ N`, `R_t ⊆ N(t) ∩ N` (t = x, y, z),
    `|R_t| ≥ 3`, `|N| < |R_x| + |R_y| + |R_z|` ⇒ C8 (cycle `v a x k0 y c z b`; the edge `v k0` is not used).
-/

@[expose] public section
namespace K4D9S
open SimpleGraph Finset K4D10M

variable {V : Type*} [DecidableEq V]

theorem k4pN (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype V] (k : Fin 4 → V)
    (hk : ∀ i j, i ≠ j → G.Adj (k i) (k j)) (v : V) (hv : ∀ i, ¬ G.Adj v (k i)) (N : Finset V)
    (hN : ∀ r ∈ N, G.Adj v r) (R : Fin 4 → Finset V)
    (hR : ∀ i, ∀ r ∈ R i, G.Adj (k i) r ∧ r ∈ N) (h3 : ∀ i, 3 ≤ (R i).card)
    (hsum : N.card < ∑ i, (R i).card) : cycleGraph 8 ⊑ G := by
  have hR' : ∀ i, ∀ r ∈ R i, G.Adj (k i) r ∧ G.Adj v r := fun i r h => ⟨(hR i r h).1, hN r (hR i r h).2⟩
  have hmeet : ∃ y z : Fin 4, y ≠ z ∧ ∃ c, c ∈ R y ∧ c ∈ R z := by
    by_contra hc
    push Not at hc
    have hdis : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ j ∈ (Finset.univ : Finset (Fin 4)), i ≠ j →
        Disjoint (R i) (R j) := fun i _ j _ hij =>
      Finset.disjoint_left.2 (fun c hci hcj => hc i j hij c hci hcj)
    have hcard := Finset.card_biUnion hdis
    have hsub : (Finset.univ : Finset (Fin 4)).biUnion R ⊆ N := by
      intro r hr
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hr
      exact (hR i r hi).2
    have := Finset.card_le_card hsub
    omega
  obtain ⟨y, z, hyz, c, hcy, hcz⟩ := hmeet
  obtain ⟨x, w, hxy, hxz, hwy, hwz, hxw⟩ := other_two y z hyz
  obtain ⟨a, ha, hac, -⟩ := exists_ne2 (R x) (by have := h3 x; omega) c c
  obtain ⟨b, hb, hba, hbc⟩ := exists_ne2 (R w) (by have := h3 w; omega) a c
  have rv : ∀ {i r}, r ∈ R i → r ≠ v := fun {i r} h e => G.loopless.irrefl v (by simpa [e] using (hR' i r h).2)
  have rk : ∀ {i r} (j : Fin 4), r ∈ R i → r ≠ k j := fun {i r} j h e => hv j (e ▸ (hR' i r h).2)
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
  refine c8_list G v a (k x) (k y) c (k z) (k w) b ?_ (hR' x a ha).2 (hR' x a ha).1.symm (hk x y hxy)
    (hR' y c hcy).1 (hR' z c hcz).1.symm (hk z w (Ne.symm hwz)) (hR' w b hb).1 (hR' w b hb).2.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    List.mem_singleton, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
  first | assumption | exact Ne.symm ‹_›

/-- core of `k3pN`: `c ∈ R_y ∩ R_z` gives the C8 `v a x k0 y c z b`. -/
theorem k3core (G : SimpleGraph V) [DecidableRel G.Adj] (k0 x y z v : V)
    (h0x : G.Adj k0 x) (h0y : G.Adj k0 y) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h0z : k0 ≠ z) (hv0 : v ≠ k0) (vx : v ≠ x) (vy : v ≠ y) (vz : v ≠ z)
    (hvx : ¬ G.Adj v x) (hvy : ¬ G.Adj v y) (hvz : ¬ G.Adj v z)
    (Rx Ry Rz : Finset V) (hRx : ∀ r ∈ Rx, G.Adj x r ∧ G.Adj v r ∧ r ≠ k0)
    (hRy : ∀ r ∈ Ry, G.Adj y r ∧ G.Adj v r ∧ r ≠ k0) (hRz : ∀ r ∈ Rz, G.Adj z r ∧ G.Adj v r ∧ r ≠ k0)
    (h3x : 3 ≤ Rx.card) (h3z : 3 ≤ Rz.card) (c : V) (hcy : c ∈ Ry) (hcz : c ∈ Rz) :
    cycleGraph 8 ⊑ G := by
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
  have q1 := G.ne_of_adj h0x; have q2 := G.ne_of_adj h0y
  refine c8_list G v a x k0 y c z b ?_ Ax.2.1 Ax.1.symm h0x.symm h0y Cy.1 Cz.1.symm Bz.1 Bz.2.1.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    List.mem_singleton, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
  first | assumption | exact Ne.symm ‹_›

theorem k3pN (G : SimpleGraph V) [DecidableRel G.Adj] (k0 x y z v : V)
    (h0x : G.Adj k0 x) (h0y : G.Adj k0 y) (h0z : G.Adj k0 z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hv0 : v ≠ k0) (vx : v ≠ x) (vy : v ≠ y) (vz : v ≠ z)
    (hvx : ¬ G.Adj v x) (hvy : ¬ G.Adj v y) (hvz : ¬ G.Adj v z)
    (N : Finset V) (hN : ∀ r ∈ N, G.Adj v r) (hk0 : k0 ∉ N)
    (Rx Ry Rz : Finset V) (hRx : ∀ r ∈ Rx, G.Adj x r ∧ r ∈ N)
    (hRy : ∀ r ∈ Ry, G.Adj y r ∧ r ∈ N) (hRz : ∀ r ∈ Rz, G.Adj z r ∧ r ∈ N)
    (h3x : 3 ≤ Rx.card) (h3y : 3 ≤ Ry.card) (h3z : 3 ≤ Rz.card) (hsum : N.card < Rx.card + Ry.card + Rz.card) :
    cycleGraph 8 ⊑ G := by
  have cv : ∀ {t : V} {R : Finset V}, (∀ r ∈ R, G.Adj t r ∧ r ∈ N) → ∀ r ∈ R, G.Adj t r ∧ G.Adj v r ∧ r ≠ k0 :=
    fun h r hr => ⟨(h r hr).1, hN r (h r hr).2, fun e => hk0 (e ▸ (h r hr).2)⟩
  by_cases hyz' : (Ry ∩ Rz).Nonempty
  · obtain ⟨c, hc⟩ := hyz'
    exact k3core G k0 x y z v h0x h0y hxy hxz hyz (G.ne_of_adj h0z) hv0 vx vy vz hvx hvy hvz Rx Ry Rz (cv hRx) (cv hRy)
      (cv hRz) h3x h3z c (Finset.mem_inter.1 hc).1 (Finset.mem_inter.1 hc).2
  by_cases hxy' : (Rx ∩ Ry).Nonempty
  · -- roles (z, x, y): cycle v a z k0 x c y b
    obtain ⟨c, hc⟩ := hxy'
    exact k3core G k0 z x y v h0z h0x hxz.symm hyz.symm hxy (G.ne_of_adj h0y) hv0 vz vx vy hvz hvx hvy Rz Rx Ry (cv hRz)
      (cv hRx) (cv hRy) h3z h3y c (Finset.mem_inter.1 hc).1 (Finset.mem_inter.1 hc).2
  by_cases hxz' : (Rx ∩ Rz).Nonempty
  · -- roles (y, x, z): cycle v a y k0 x c z b
    obtain ⟨c, hc⟩ := hxz'
    exact k3core G k0 y x z v h0y h0x hxy.symm hyz hxz (G.ne_of_adj h0z) hv0 vy vx vz hvy hvx hvz Ry Rx Rz (cv hRy)
      (cv hRx) (cv hRz) h3y h3z c (Finset.mem_inter.1 hc).1 (Finset.mem_inter.1 hc).2
  exfalso
  rw [Finset.not_nonempty_iff_eq_empty] at hyz' hxy' hxz'
  have u1 := Finset.card_union_add_card_inter Rx Ry
  have u2 := Finset.card_union_add_card_inter (Rx ∪ Ry) Rz
  rw [Finset.union_inter_distrib_right, hxz', hyz', Finset.union_empty, Finset.card_empty] at u2
  rw [hxy', Finset.card_empty] at u1
  have hsub : Rx ∪ Ry ∪ Rz ⊆ N := by
    intro r hr
    rcases Finset.mem_union.1 hr with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact (hRx r h).2
      · exact (hRy r h).2
    · exact (hRz r h).2
  have := Finset.card_le_card hsub
  omega

end K4D9S
end

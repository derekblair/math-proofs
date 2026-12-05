module

public import K4D10M.Class15

/-!
K4D9A.Rules — gate 0A rules K13P and P3W (GATE0A.md §1, rules 1–2) as Mathlib graph lemmas (native, Neon review pending).
The sets `R_t` are common neighbourhoods CN(W, v, t) ⊆ N(v) (supplied by SL in the cell setting); here they are arbitrary
finsets of common G-neighbours, so the lemmas are pure pigeonhole + explicit C8.
* `k13p`: u0 ~ x, y, z; v ≁ x, y, z; R_t ⊆ N(v) ∩ N(t) − {u0}, all inside a finset N (in the cell: N_W(v), |N| ≤ cap_v), |R_t| ≥ 3, Σ |R_t| > |N| ⇒ C8
  (v − a − x − u0 − y − c0 − z − b − v after relabelling).
* `p3w`: v ≁ x, y, z (no edges among x, y, z needed); sets A (middle), B, D ⊆ N(v), all inside a finset N (|N| ≤ cap_v in the cell), with |B|, |D| ≥ 3, |A| ≥ 4,
  max(|B|, |D|) ≥ 4, |A| + |B| > |N|, |A| + |D| > |N| ⇒ C8 (v − a − i − c0 − j − d0 − k − b − v). GATE0A's third
  condition r0 + r1 + r2 ≥ cap_v + 3 is not needed: it follows from |A| + |B| > |N| and |D| ≥ 3 (Lean found it unused).
-/

@[expose] public section
namespace K4D9A
open SimpleGraph K4D10M

variable {V : Type*} [DecidableEq V]

theorem ne_of_adj_v {G : SimpleGraph V} {v r : V} (h : G.Adj v r) : r ≠ v := fun e => G.loopless.irrefl v (by simpa [e] using h)
theorem ne_of_adj_nadj {G : SimpleGraph V} {v r t : V} (h : G.Adj v r) (ht : ¬ G.Adj v t) : r ≠ t := fun e => ht (e ▸ h)

/-- K13P core: c0 ∈ N(p) ∩ N(q) ∩ N(v) − {u0}, |R_t| ≥ 3, |R_q| ≥ 2: v − a − t − u0 − p − c0 − q − b − v -/
theorem k13p_core (G : SimpleGraph V) (u0 t p q v : V) (h0t : G.Adj u0 t) (h0p : G.Adj u0 p)
    (hvt : ¬ G.Adj v t) (hvp : ¬ G.Adj v p) (hvq : ¬ G.Adj v q)
    (d1 : v ≠ u0) (d2 : v ≠ t) (d3 : v ≠ p) (d4 : v ≠ q) (d5 : u0 ≠ t) (d6 : u0 ≠ p) (d7 : u0 ≠ q)
    (d8 : t ≠ p) (d9 : t ≠ q) (d10 : p ≠ q)
    (Rt Rq : Finset V) (hRt : ∀ r ∈ Rt, G.Adj t r ∧ G.Adj v r ∧ r ≠ u0) (hRq : ∀ r ∈ Rq, G.Adj q r ∧ G.Adj v r ∧ r ≠ u0)
    (c0 : V) (hc0p : G.Adj p c0) (hc0q : G.Adj q c0) (hc0v : G.Adj v c0) (hc0u : c0 ≠ u0)
    (h3t : 3 ≤ Rt.card) (h2q : 2 ≤ Rq.card) : cycleGraph 8 ⊑ G := by
  obtain ⟨b, hb, hbc⟩ := exists_ne1 Rq (by omega) c0
  obtain ⟨a, ha, hab, hac⟩ := exists_ne2 Rt (by omega) b c0
  have A := hRt a ha; have B := hRq b hb
  have e1 := ne_of_adj_v A.2.1; have e2 := ne_of_adj_v B.2.1; have e3 := ne_of_adj_v hc0v
  have f1 := ne_of_adj_nadj A.2.1 hvt; have f2 := ne_of_adj_nadj A.2.1 hvp; have f3 := ne_of_adj_nadj A.2.1 hvq
  have g1 := ne_of_adj_nadj B.2.1 hvt; have g2 := ne_of_adj_nadj B.2.1 hvp; have g3 := ne_of_adj_nadj B.2.1 hvq
  have i1 := ne_of_adj_nadj hc0v hvt; have i2 := ne_of_adj_nadj hc0v hvp; have i3 := ne_of_adj_nadj hc0v hvq
  have j1 := A.2.2; have j2 := B.2.2
  refine c8_list G v a t u0 p c0 q b ?_ A.2.1 A.1.symm h0t.symm h0p hc0p hc0q.symm B.1 B.2.1.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    List.mem_singleton, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
  first | assumption | exact Ne.symm ‹_›

theorem k13p (G : SimpleGraph V) (u0 x y z v : V)
    (h0x : G.Adj u0 x) (h0y : G.Adj u0 y) (h0z : G.Adj u0 z)
    (hvx : ¬ G.Adj v x) (hvy : ¬ G.Adj v y) (hvz : ¬ G.Adj v z) (hnd : [v, u0, x, y, z].Nodup)
    (Rx Ry Rz : Finset V) (hRx : ∀ r ∈ Rx, G.Adj x r ∧ G.Adj v r ∧ r ≠ u0)
    (hRy : ∀ r ∈ Ry, G.Adj y r ∧ G.Adj v r ∧ r ≠ u0) (hRz : ∀ r ∈ Rz, G.Adj z r ∧ G.Adj v r ∧ r ≠ u0)
    (h3x : 3 ≤ Rx.card) (h3y : 3 ≤ Ry.card) (h3z : 3 ≤ Rz.card) (N : Finset V) (hNx : Rx ⊆ N) (hNy : Ry ⊆ N)
    (hNz : Rz ⊆ N) (hsum : N.card < Rx.card + Ry.card + Rz.card) : cycleGraph 8 ⊑ G := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hnd
  have hmeet : (Rx ∩ Ry).Nonempty ∨ (Rx ∩ Rz).Nonempty ∨ (Ry ∩ Rz).Nonempty := by
    by_contra hc
    simp only [not_or, Finset.not_nonempty_iff_eq_empty] at hc
    obtain ⟨c1, c2, c3⟩ := hc
    have u1 := Finset.card_union_add_card_inter Rx Ry
    have u2 := Finset.card_union_add_card_inter (Rx ∪ Ry) Rz
    rw [Finset.union_inter_distrib_right, c2, c3, Finset.union_empty, Finset.card_empty] at u2
    rw [c1, Finset.card_empty] at u1
    have hsub : Rx ∪ Ry ∪ Rz ⊆ N := Finset.union_subset (Finset.union_subset hNx hNy) hNz
    have := Finset.card_le_card hsub
    omega
  rcases hmeet with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · have h1 := hRx c (Finset.mem_inter.1 hc).1; have h2 := hRy c (Finset.mem_inter.1 hc).2
    exact k13p_core G u0 z x y v h0z h0x hvz hvx hvy n1 n4 n2 n3 n7 n5 n6 (Ne.symm n9) (Ne.symm n10) n8 Rz Ry hRz hRy c
      h1.1 h2.1 h1.2.1 h1.2.2 h3z (by omega)
  · have h1 := hRx c (Finset.mem_inter.1 hc).1; have h2 := hRz c (Finset.mem_inter.1 hc).2
    exact k13p_core G u0 y x z v h0y h0x hvy hvx hvz n1 n3 n2 n4 n6 n5 n7 (Ne.symm n8) n10 n9 Ry Rz hRy hRz c
      h1.1 h2.1 h1.2.1 h1.2.2 h3y (by omega)
  · have h1 := hRy c (Finset.mem_inter.1 hc).1; have h2 := hRz c (Finset.mem_inter.1 hc).2
    exact k13p_core G u0 x y z v h0x h0y hvx hvy hvz n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 Rx Rz hRx hRz c
      h1.1 h2.1 h1.2.1 h1.2.2 h3x (by omega)

/-- P3W core: c0 ∈ N(i) ∩ N(j), d0 ∈ N(j) ∩ N(k), both in N(v), c0 ≠ d0, |R_i| ≥ 3, |R_k| ≥ 4 -/
theorem p3w_core (G : SimpleGraph V) (v i j k : V) (hvi : ¬ G.Adj v i) (hvj : ¬ G.Adj v j) (hvk : ¬ G.Adj v k)
    (d1 : v ≠ i) (d2 : v ≠ j) (d3 : v ≠ k) (d4 : i ≠ j) (d5 : i ≠ k) (d6 : j ≠ k)
    (Ri Rk : Finset V) (hRi : ∀ r ∈ Ri, G.Adj i r ∧ G.Adj v r) (hRk : ∀ r ∈ Rk, G.Adj k r ∧ G.Adj v r)
    (c0 d0 : V) (hc0i : G.Adj i c0) (hc0j : G.Adj j c0) (hd0j : G.Adj j d0) (hd0k : G.Adj k d0)
    (hc0v : G.Adj v c0) (hd0v : G.Adj v d0) (hcd : c0 ≠ d0) (h3i : 3 ≤ Ri.card) (h4k : 4 ≤ Rk.card) :
    cycleGraph 8 ⊑ G := by
  obtain ⟨a, ha, hac, had⟩ := exists_ne2 Ri (by omega) c0 d0
  obtain ⟨b, hb, hba, hbc, hbd⟩ := exists_ne3 Rk (by omega) a c0 d0
  have A := hRi a ha; have B := hRk b hb
  have e1 := ne_of_adj_v A.2; have e2 := ne_of_adj_v B.2; have e3 := ne_of_adj_v hc0v; have e4 := ne_of_adj_v hd0v
  have f1 := ne_of_adj_nadj A.2 hvi; have f2 := ne_of_adj_nadj A.2 hvj; have f3 := ne_of_adj_nadj A.2 hvk
  have g1 := ne_of_adj_nadj B.2 hvi; have g2 := ne_of_adj_nadj B.2 hvj; have g3 := ne_of_adj_nadj B.2 hvk
  have i1 := ne_of_adj_nadj hc0v hvi; have i2 := ne_of_adj_nadj hc0v hvj; have i3 := ne_of_adj_nadj hc0v hvk
  have k1 := ne_of_adj_nadj hd0v hvi; have k2 := ne_of_adj_nadj hd0v hvj; have k3 := ne_of_adj_nadj hd0v hvk
  refine c8_list G v a i c0 j d0 k b ?_ A.2 A.1.symm hc0i hc0j.symm hd0j hd0k.symm B.1 B.2.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    List.mem_singleton, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
  first | assumption | exact Ne.symm ‹_›

theorem inter_nonempty_of_card {s t S : Finset V} (hs : s ⊆ S) (ht : t ⊆ S) (h : S.card < s.card + t.card) :
    (s ∩ t).Nonempty := by
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  have u := Finset.card_union_add_card_inter s t
  rw [hc, Finset.card_empty] at u
  have := Finset.card_le_card (Finset.union_subset hs ht)
  omega

/-- P3W: A is the middle (largest) set -/
theorem p3w (G : SimpleGraph V) (v a b d : V)
    (hva : ¬ G.Adj v a) (hvb : ¬ G.Adj v b) (hvd : ¬ G.Adj v d)
    (d1 : v ≠ a) (d2 : v ≠ b) (d3 : v ≠ d) (d4 : a ≠ b) (d5 : a ≠ d) (d6 : b ≠ d)
    (A B D : Finset V) (hA : ∀ r ∈ A, G.Adj a r ∧ G.Adj v r) (hB : ∀ r ∈ B, G.Adj b r ∧ G.Adj v r)
    (hD : ∀ r ∈ D, G.Adj d r ∧ G.Adj v r)
    (hA4 : 4 ≤ A.card) (hB3 : 3 ≤ B.card) (hD3 : 3 ≤ D.card) (hBD4 : 4 ≤ B.card ∨ 4 ≤ D.card)
    (N : Finset V) (sA : A ⊆ N) (sB : B ⊆ N) (sD : D ⊆ N)
    (hAB : N.card < A.card + B.card) (hAD : N.card < A.card + D.card) : cycleGraph 8 ⊑ G := by
  -- two distinct connectors through a common middle give the cycle
  have fin1 : ∀ c e, c ∈ A ∩ B → e ∈ A ∩ D → c ≠ e → cycleGraph 8 ⊑ G := by
    intro c e hc he hce
    have c1 := hA c (Finset.mem_inter.1 hc).1; have c2 := hB c (Finset.mem_inter.1 hc).2
    have e1 := hA e (Finset.mem_inter.1 he).1; have e2 := hD e (Finset.mem_inter.1 he).2
    rcases hBD4 with h4 | h4
    · exact p3w_core G v d a b hvd hva hvb d3 d1 d2 (Ne.symm d5) (Ne.symm d6) d4 D B hD hB e c e2.1 e1.1 c1.1 c2.1
        e1.2 c1.2 (Ne.symm hce) hD3 h4
    · exact p3w_core G v b a d hvb hva hvd d2 d1 d3 (Ne.symm d4) d6 d5 B D hB hD c e c2.1 c1.1 e1.1 e2.1
        c1.2 e1.2 hce hB3 h4
  obtain ⟨c, hc⟩ := inter_nonempty_of_card sA sB hAB
  obtain ⟨e, he⟩ := inter_nonempty_of_card sA sD hAD
  by_cases hce : c ≠ e
  · exact fin1 c e hc he hce
  push Not at hce
  subst hce
  by_cases h1 : ∃ c' ∈ A ∩ B, c' ≠ c
  · obtain ⟨c', hc', hne⟩ := h1; exact fin1 c' c hc' he hne
  by_cases h2 : ∃ e' ∈ A ∩ D, e' ≠ c
  · obtain ⟨e', he', hne⟩ := h2; exact fin1 c e' hc he' (Ne.symm hne)
  push Not at h1 h2
  have cAB : (A ∩ B).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => (h1 x hx).trans (h1 y hy).symm
  have cAD : (A ∩ D).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => (h2 x hx).trans (h2 y hy).symm
  -- inclusion–exclusion: |B ∩ D| ≥ 2
  have u1 := Finset.card_union_add_card_inter A B
  have u2 := Finset.card_union_add_card_inter (A ∪ B) D
  have u3 := Finset.card_union_add_card_inter (A ∩ D) (B ∩ D)
  rw [Finset.union_inter_distrib_right] at u2
  have ht : c ∈ (A ∩ D) ∩ (B ∩ D) :=
    Finset.mem_inter.2 ⟨he, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hc).2, (Finset.mem_inter.1 he).2⟩⟩
  have ht1 : 1 ≤ ((A ∩ D) ∩ (B ∩ D)).card := Finset.card_pos.2 ⟨c, ht⟩
  have hU := Finset.card_le_card (Finset.union_subset (Finset.union_subset sA sB) sD)
  have hBD : 2 ≤ (B ∩ D).card := by omega
  obtain ⟨f, hf, hfc⟩ := exists_ne1 (B ∩ D) (by omega) c
  have f1 := hB f (Finset.mem_inter.1 hf).1; have f2 := hD f (Finset.mem_inter.1 hf).2
  have c1 := hA c (Finset.mem_inter.1 hc).1; have c2 := hB c (Finset.mem_inter.1 hc).2
  -- middle b: d − f − b − c − a, ends D (≥ 3) and A (≥ 4)
  exact p3w_core G v d b a hvd hvb hva d3 d2 d1 (Ne.symm d6) (Ne.symm d5) (Ne.symm d4) D A hD hA f c f2.1 f1.1 c2.1 c1.1
    f1.2 c1.2 hfc hD3 hA4

end K4D9A
end

module

public import K4D10M.Class15
public import K4D10G.Cell43.Setup
public import K4D10W.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
  `K4D10W.Close`: the graph side of the (7,0) class closers (native, Neon review pending). For an enumeration `u` of
  `U` and counts `n_i = |extNbrs C U (u i)|`, the abstract closers `K4Cl`, `K4PCl`, `C5Cl`, `C1Cl` of `K4D10W.Defs`
  hold, via `K4D10M.k4sl`, `k4psl2` (K4P′ with realizers in `N(v) − k0`, so |N(v) − k0| ≤ 9), `class5`, `class1`.
-/

@[expose] public section
namespace K4D10W
open SimpleGraph KGen K4D10M K4D10G.Cell43

section
variable {V : Type*} [DecidableEq V]

theorem k4p2 (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype V] (k0 x y z v : V)
    (h0x : G.Adj k0 x) (h0y : G.Adj k0 y) (h0z : G.Adj k0 z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz : G.Adj y z) (hv0 : G.Adj v k0) (hvx : ¬ G.Adj v x) (hvy : ¬ G.Adj v y) (hvz : ¬ G.Adj v z)
    (Rx Ry Rz : Finset V) (hRx : ∀ r ∈ Rx, G.Adj x r ∧ G.Adj v r ∧ r ≠ k0)
    (hRy : ∀ r ∈ Ry, G.Adj y r ∧ G.Adj v r ∧ r ≠ k0) (hRz : ∀ r ∈ Rz, G.Adj z r ∧ G.Adj v r ∧ r ≠ k0)
    (h3x : 3 ≤ Rx.card) (h3z : 3 ≤ Rz.card) (hsum : ((G.neighborFinset v).erase k0).card < Ry.card + Rz.card) :
    cycleGraph 8 ⊑ G := by
  have hmeet : (Ry ∩ Rz).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    have hu := Finset.card_union_add_card_inter Ry Rz
    rw [hc, Finset.card_empty] at hu
    have hsub : Ry ∪ Rz ⊆ (G.neighborFinset v).erase k0 := by
      intro r hr
      rcases Finset.mem_union.1 hr with h | h
      · exact Finset.mem_erase.2 ⟨(hRy r h).2.2, (mem_neighborFinset G v r).2 (hRy r h).2.1⟩
      · exact Finset.mem_erase.2 ⟨(hRz r h).2.2, (mem_neighborFinset G v r).2 (hRz r h).2.1⟩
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


theorem k4psl2 (G C : SimpleGraph V) [DecidableRel G.Adj] [Fintype V] (hsc : SC G C) (k0 x y z v : V)
    (h0x : G.Adj k0 x) (h0y : G.Adj k0 y) (h0z : G.Adj k0 z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz : G.Adj y z) (hv0 : G.Adj v k0) (hvx : ¬ G.Adj v x) (hvy : ¬ G.Adj v y) (hvz : ¬ G.Adj v z)
    (Xx Xy Xz Xv : Finset V) (hXx : ∀ w ∈ Xx, C.Adj x w ∧ w ≠ k0) (hXy : ∀ w ∈ Xy, C.Adj y w ∧ w ≠ k0)
    (hXz : ∀ w ∈ Xz, C.Adj z w ∧ w ≠ k0) (hXv : ∀ w ∈ Xv, C.Adj v w ∧ w ≠ k0)
    (h5x : 5 ≤ Xx.card) (h5z : 5 ≤ Xz.card) (h5v : 5 ≤ Xv.card)
    (hsum : ((G.neighborFinset v).erase k0).card < min (Xy.card - 2) (Xv.card - 2) + min (Xz.card - 2) (Xv.card - 2)) :
    cycleGraph 8 ⊑ G := by
  by_contra hfree
  have hle := hsc.1
  have vx : x ≠ v := fun e => hvy (e ▸ hxy)
  have vy : y ≠ v := fun e => hvx (e ▸ hxy.symm)
  have vz : z ≠ v := fun e => hvx (e ▸ hxz.symm)
  -- the SL choice for one vertex t ∈ {x, y, z}
  have pick : ∀ t (Xt : Finset V), t ≠ v → ¬ G.Adj v t → (∀ w ∈ Xt, C.Adj t w ∧ w ≠ k0) →
      ∃ R : Finset V, (∀ r ∈ R, G.Adj t r ∧ G.Adj v r ∧ r ≠ k0) ∧ min (Xt.card - 2) (Xv.card - 2) ≤ R.card := by
    intro t Xt htv hvt hXt
    rcases sl_or G C hsc t v htv (fun h => hvt h.symm) Xt Xv (fun w hw => (hXt w hw).1)
      (fun w hw => (hXv w hw).1) hfree with h | h
    · refine ⟨Xt.filter (G.Adj v), fun r hr => ?_, le_trans (min_le_left _ _) h⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr; exact ⟨hle (hXt r h1).1, h2, (hXt r h1).2⟩
    · refine ⟨Xv.filter (G.Adj t), fun r hr => ?_, le_trans (min_le_right _ _) h⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr; exact ⟨h2, hle (hXv r h1).1, (hXv r h1).2⟩
  obtain ⟨Rx, hRx, cx⟩ := pick x Xx vx hvx hXx
  obtain ⟨Ry, hRy, cy⟩ := pick y Xy vy hvy hXy
  obtain ⟨Rz, hRz, cz⟩ := pick z Xz vz hvz hXz
  exact hfree (k4p2 G k0 x y z v h0x h0y h0z hxy hxz hyz hv0 hvx hvy hvz Rx Ry Rz hRx hRy hRz
    (by have := min_le_left (Xx.card - 2) (Xv.card - 2); omega)
    (by omega) (by omega))


end

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- non-edge indicator on an enumeration `u`. -/
def bInd (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 7 → V) (i j : Fin 7) : ℕ :=
  if G.Adj (u i) (u j) then 0 else 1

theorem bInd_zero {G : SimpleGraph V} [DecidableRel G.Adj] {u : Fin 7 → V} {i j : Fin 7} :
    bInd G u i j = 0 ↔ G.Adj (u i) (u j) := by
  unfold bInd; split_ifs with h <;> simp [h]

theorem bInd_one {G : SimpleGraph V} [DecidableRel G.Adj] {u : Fin 7 → V} {i j : Fin 7} :
    bInd G u i j = 1 ↔ ¬ G.Adj (u i) (u j) := by
  unfold bInd; split_ifs with h <;> simp [h]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
  (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (u : Fin 7 → V)
  (hu_mem : ∀ i, u i ∈ U) (hu_inj : Function.Injective u)

include hC hC8 hdeg in
theorem k4cl_of : K4Cl (bInd G u) (fun i => (extNbrs C U (u i)).card) := by
  intro k0 k1 k2 k3 v _ e01 e02 e03 e12 e13 e23 f0 f1 f2 f3 r0 r1 r2 r3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 cv hs
  beta_reduce at *
  have A : ∀ {i j}, bInd G u i j = 0 → G.Adj (u i) (u j) := fun h => bInd_zero.1 h
  have N : ∀ {i j}, bInd G u i j = 1 → ¬ G.Adj (u i) (u j) := fun h => bInd_one.1 h
  have hd := hdeg (u v)
  rw [← card_neighborFinset_eq_degree] at hd
  have m0 : r0 ≤ min ((extNbrs C U (u k0)).card - 2) ((extNbrs C U (u v)).card - 2) := le_min (by omega) (by omega)
  have m1 : r1 ≤ min ((extNbrs C U (u k1)).card - 2) ((extNbrs C U (u v)).card - 2) := le_min (by omega) (by omega)
  have m2 : r2 ≤ min ((extNbrs C U (u k2)).card - 2) ((extNbrs C U (u v)).card - 2) := le_min (by omega) (by omega)
  have m3 : r3 ≤ min ((extNbrs C U (u k3)).card - 2) ((extNbrs C U (u v)).card - 2) := le_min (by omega) (by omega)
  refine free_of G hC8 (k4sl G (edgeInducedGraph G C hC.1) (sc_of G C hC) ![u k0, u k1, u k2, u k3] ?_ (u v) ?_
    (fun i => extNbrs C U (![u k0, u k1, u k2, u k3] i)) (extNbrs C U (u v))
    (fun i w hw => (Finset.mem_filter.1 hw).2.2) (fun w hw => (Finset.mem_filter.1 hw).2.2) ?_ (by simpa using cv) ?_)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> first | exact A e01 | exact (A e01).symm | exact A e02 | exact (A e02).symm | exact A e03 | exact (A e03).symm | exact A e12 | exact (A e12).symm | exact A e13 | exact (A e13).symm | exact A e23 | exact (A e23).symm
  · intro i
    fin_cases i <;> simp <;> first | exact N f0 | exact N f1 | exact N f2 | exact N f3
  · intro i
    fin_cases i <;> simp <;> first | exact c0 | exact c1 | exact c2 | exact c3
  · rw [Fin.sum_univ_four]
    show (G.neighborFinset (u v)).card <
      min ((extNbrs C U (u k0)).card - 2) ((extNbrs C U (u v)).card - 2) + min ((extNbrs C U (u k1)).card - 2) ((extNbrs C U (u v)).card - 2) + min ((extNbrs C U (u k2)).card - 2) ((extNbrs C U (u v)).card - 2) + min ((extNbrs C U (u k3)).card - 2) ((extNbrs C U (u v)).card - 2)
    omega

include hC hC8 hdeg hu_mem in
theorem k4pcl_of : K4PCl (bInd G u) (fun i => (extNbrs C U (u i)).card) := by
  intro k0 x y z v _ e0x e0y e0z exy exz eyz ev0 fx fy fz ry rz a1 a2 a3 a4 cx cz cv hs
  beta_reduce at *
  have A : ∀ {i j}, bInd G u i j = 0 → G.Adj (u i) (u j) := fun h => bInd_zero.1 h
  have N : ∀ {i j}, bInd G u i j = 1 → ¬ G.Adj (u i) (u j) := fun h => bInd_one.1 h
  have hd := hdeg (u v)
  rw [← card_neighborFinset_eq_degree] at hd
  have he := Finset.card_erase_of_mem ((mem_neighborFinset G (u v) (u k0)).2 (A ev0))
  have my : ry ≤ min ((extNbrs C U (u y)).card - 2) ((extNbrs C U (u v)).card - 2) := le_min (by omega) (by omega)
  have mz : rz ≤ min ((extNbrs C U (u z)).card - 2) ((extNbrs C U (u v)).card - 2) := le_min (by omega) (by omega)
  have hk0 : ∀ t, ∀ w ∈ extNbrs C U (u t), (edgeInducedGraph G C hC.1).Adj (u t) w ∧ w ≠ u k0 := fun t w hw =>
    ⟨(Finset.mem_filter.1 hw).2.2, fun e => (Finset.mem_filter.1 hw).2.1 (e ▸ hu_mem k0)⟩
  exact free_of G hC8 (k4psl2 G (edgeInducedGraph G C hC.1) (sc_of G C hC) (u k0) (u x) (u y) (u z) (u v)
    (A e0x) (A e0y) (A e0z) (A exy) (A exz) (A eyz) (A ev0) (N fx) (N fy) (N fz) _ _ _ _ (hk0 x) (hk0 y) (hk0 z)
    (hk0 v) cx cz cv (by omega))

include hC hC8 hdeg hu_mem hu_inj in
theorem c5cl_of : C5Cl (bInd G u) (fun i => (extNbrs C U (u i)).card) := by
  intro a ha e45 e46 f04 f05 f06 c0 c4 c5 c6
  beta_reduce at *
  have hd := hdeg (u (a 0))
  rw [← card_neighborFinset_eq_degree] at hd
  have hX : ∀ i, ∀ w ∈ extNbrs C U (u (a i)), (edgeInducedGraph G C hC.1).Adj ((u ∘ a) i) w ∧ w ∈ Finset.univ \ U :=
    fun i w hw => ⟨(Finset.mem_filter.1 hw).2.2, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2.1⟩⟩
  exact free_of G hC8 (class5 G (edgeInducedGraph G C hC.1) (sc_of G C hC) (u ∘ a) (hu_inj.comp ha)
    (Finset.univ \ U) (fun i h => (Finset.mem_sdiff.1 h).2 (hu_mem _)) (bInd_zero.1 e45) (bInd_zero.1 e46)
    (bInd_one.1 f04) (bInd_one.1 f05) (bInd_one.1 f06) _ _ _ _ (hX 0) (hX 4) (hX 5) (hX 6) c0 c4 c5 c6
    (G.neighborFinset (u (a 0))) (fun w h => (mem_neighborFinset G _ w).2 h) hd)

include hC hC8 hu_mem hu_inj in
theorem c1cl_of : C1Cl (bInd G u) (fun i => (extNbrs C U (u i)).card) := by
  intro a ha e01 e02 e03 e04 e12 e13 e14 e56 f23 f52 f53 f54 f62 f63 f64 c2 c3 c4 c5 c6
  beta_reduce at *
  have A : ∀ {i j}, bInd G u i j = 0 → G.Adj (u i) (u j) := fun h => bInd_zero.1 h
  have N : ∀ {i j}, bInd G u i j = 1 → ¬ G.Adj (u i) (u j) := fun h => bInd_one.1 h
  refine free_of G hC8 (class1 G (edgeInducedGraph G C hC.1) (sc_of G C hC) (u ∘ a) (hu_inj.comp ha)
    (Finset.univ \ U) (fun i h => (Finset.mem_sdiff.1 h).2 (hu_mem _)) (A e01) ?_ ?_ (A e56) (N f23) ?_ ?_
    (fun i => extNbrs C U (u (a i)))
    (fun i w hw => ⟨(Finset.mem_filter.1 hw).2.2, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2.1⟩⟩)
    ?_ c5 c6)
  · rintro i (rfl | rfl | rfl)
    exacts [A e02, A e03, A e04]
  · rintro i (rfl | rfl | rfl)
    exacts [A e12, A e13, A e14]
  · rintro i (rfl | rfl | rfl)
    exacts [N f52, N f53, N f54]
  · rintro i (rfl | rfl | rfl)
    exacts [N f62, N f63, N f64]
  · rintro i (rfl | rfl | rfl)
    exacts [c2, c3, c4]

end K4D10W
end

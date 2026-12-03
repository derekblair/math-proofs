module

public import K4D9A.Paths
public import K4D9A.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
K4D9A.Close — the graph side of the gate-0A closers (native, Neon review pending).
For a strong clique `C` (`SC G C`) in a C8-free `G`, an injective enumeration `u : Fin 7 → V` of `U` outside `W`,
sets `X i` of C-neighbours of `u i` in `W`, and the Δ = 9 bound `|N_W(u i)| ≤ capV` (`nW_cap`, from `deg ≤ 9`),
all closers of `K4D9A.Defs` hold for `b = bI G u`, `n i = |X i|` (`cl9a_of`).
-/

@[expose] public section
namespace K4D9A
open SimpleGraph K4D10M

variable {V : Type*} [DecidableEq V]

/-- non-edge indicator on an enumeration (`bI G u i i = 1`) -/
def bI (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 7 → V) (i j : Fin 7) : ℕ :=
  if G.Adj (u i) (u j) then 0 else 1

theorem bI_zero {G : SimpleGraph V} [DecidableRel G.Adj] {u : Fin 7 → V} {i j : Fin 7} (h : bI G u i j = 0) :
    G.Adj (u i) (u j) := by
  unfold bI at h; split_ifs at h with h' <;> simp_all

theorem bI_one {G : SimpleGraph V} [DecidableRel G.Adj] {u : Fin 7 → V} {i j : Fin 7} (h : bI G u i j = 1) :
    ¬ G.Adj (u i) (u j) := by
  unfold bI at h; split_ifs at h with h' <;> simp_all

/-- Δ = 9: |N_W(u i)| ≤ capV (bI G u) i -/
theorem nW_cap [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (W : Finset V)
    (u : Fin 7 → V) (hu : Function.Injective u) (huW : ∀ i, u i ∉ W) (i : Fin 7) :
    (W.filter (G.Adj (u i))).card ≤ capV (bI G u) i := by
  have hB : ((Finset.univ.filter fun j => G.Adj (u i) (u j)).image u).card =
      (Finset.univ.filter fun j => G.Adj (u i) (u j)).card := Finset.card_image_of_injective _ hu
  have hS : (Finset.univ.filter fun j => G.Adj (u i) (u j)).card + ∑ j, bI G u i j = 7 := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    have : ∀ j ∈ (Finset.univ : Finset (Fin 7)), ((if G.Adj (u i) (u j) then 1 else 0) + bI G u i j) = 1 := by
      intro j _; unfold bI; split_ifs <;> rfl
    rw [Finset.sum_congr rfl this]; simp
  have hdis : Disjoint (W.filter (G.Adj (u i))) ((Finset.univ.filter fun j => G.Adj (u i) (u j)).image u) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h2
    exact huW j (Finset.mem_filter.1 h1).1
  have hsub : W.filter (G.Adj (u i)) ∪ (Finset.univ.filter fun j => G.Adj (u i) (u j)).image u ⊆
      G.neighborFinset (u i) := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · exact (G.mem_neighborFinset _ _).2 (Finset.mem_filter.1 h).2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact (G.mem_neighborFinset _ _).2 (Finset.mem_filter.1 hj).2
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, G.card_neighborFinset_eq_degree, hB] at h1
  have h2 := hdeg (u i)
  rw [Fin.sum_univ_seven] at hS
  unfold capV
  omega

section
variable (G C : SimpleGraph V) [DecidableRel G.Adj] (hsc : SC G C) (hfree : ¬ cycleGraph 8 ⊑ G)
  (W : Finset V) (u : Fin 7 → V) (hu : Function.Injective u) (huW : ∀ i, u i ∉ W)
  (X : Fin 7 → Finset V) (hX : ∀ i, ∀ w ∈ X i, C.Adj (u i) w ∧ w ∈ W)
  (hN : ∀ i, (W.filter (G.Adj (u i))).card ≤ capV (bI G u) i)

include hsc hfree hX in
theorem cn_ge (s t : Fin 7) (hst : u s ≠ u t) (hn : bI G u s t = 1) (r : ℕ) (h1 : r + 2 ≤ (X s).card)
    (h2 : r + 2 ≤ (X t).card) : r ≤ (CN G W (u s) (u t)).card := by
  have := sl_cn G C hsc W (u s) (u t) hst (bI_one hn) (X s) (X t) (hX s) (hX t) hfree
  omega

theorem cn_sub (s t : Fin 7) : CN G W (u s) (u t) ⊆ W.filter (G.Adj (u s)) := fun w hw => by
  obtain ⟨h1, h2, -⟩ := (mem_CN G).1 hw; exact Finset.mem_filter.2 ⟨h1, h2⟩

macro "ndm" h:ident : tactic => `(tactic| (have h' := List.Nodup.map hu $h; simp only [List.map_cons, List.map_nil] at h'))

include hsc hfree hu huW hX hN in
theorem cl9a_of : Cl9A (bI G u) (fun i => (X i).card) where
  k13p := by
    intro u0 x y z v hnd e0x e0y e0z fx fy fz rx ry rz a1 a2 a3 a4 a5 a6 c1 c2 c3 hs
    have hm := List.Nodup.map hu hnd
    simp only [List.map_cons, List.map_nil] at hm
    have hm' := hm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true] at hm'
    obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hm'
    have kx := cn_ge G C hsc hfree W u X hX v x n2 fx rx a2 a1
    have ky := cn_ge G C hsc hfree W u X hX v y n3 fy ry a4 a3
    have kz := cn_ge G C hsc hfree W u X hX v z n4 fz rz a6 a5
    have hR : ∀ t, ∀ r ∈ CN G W (u v) (u t), G.Adj (u t) r ∧ G.Adj (u v) r ∧ r ≠ u u0 := fun t r hr => by
      obtain ⟨h1, h2, h3⟩ := (mem_CN G).1 hr; exact ⟨h3, h2, Ne.symm (nW (huW u0) h1)⟩
    have := hN v
    exact hfree (k13p G (u u0) (u x) (u y) (u z) (u v) (bI_zero e0x) (bI_zero e0y) (bI_zero e0z) (bI_one fx)
      (bI_one fy) (bI_one fz) hm _ _ _ (hR x) (hR y) (hR z) (by omega) (by omega) (by omega) _
      (cn_sub G W u v x) (cn_sub G W u v y) (cn_sub G W u v z) (by omega))
  p3w := by
    intro v a c d hnd fa fc fd ra rc rd a1 a2 a3 a4 a5 a6 c1 c2 c3 c4 hs1 hs2
    have hm := List.Nodup.map hu hnd
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hm
    obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hm
    have ka := cn_ge G C hsc hfree W u X hX v a n1 fa ra a2 a1
    have kc := cn_ge G C hsc hfree W u X hX v c n2 fc rc a4 a3
    have kd := cn_ge G C hsc hfree W u X hX v d n3 fd rd a6 a5
    have hR : ∀ t, ∀ r ∈ CN G W (u v) (u t), G.Adj (u t) r ∧ G.Adj (u v) r := fun t r hr => by
      obtain ⟨-, h2, h3⟩ := (mem_CN G).1 hr; exact ⟨h3, h2⟩
    have := hN v
    exact hfree (p3w G (u v) (u a) (u c) (u d) (bI_one fa) (bI_one fc) (bI_one fd) n1 n2 n3 n4 n5 n6 _ _ _
      (hR a) (hR c) (hR d) (by omega) (by omega) (by omega) (by omega) _ (cn_sub G W u v a) (cn_sub G W u v c)
      (cn_sub G W u v d) (by omega) (by omega))
  p50 := by
    intro v x y p1 p2 p3 hnd fx fy e1 e2 e3 e4 cv cx cy
    have hm := List.Nodup.map hu hnd
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hm
    obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15⟩ := hm
    have hO := o5_0 G W 3 (u x) (u p1) (u p2) (u p3) (u y) (u v) (huW x) (huW p1) (huW p2) (huW p3) (huW y)
      (bI_zero e1) (bI_zero e2) (bI_zero e3) (bI_zero e4) (by nd5) (by
        intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact Ne.symm ‹_›)
    exact hfree (p5pair G C hsc W (u v) (u x) (u y) hO (huW v) (huW x) (huW y) n1 n5 (bI_one fx) (bI_one fy)
      (X v) (X x) (X y) (hX v) (hX x) (hX y) cv cx cy)
  p51e := by
    intro v x y p q hnd fx fy fxp epq eqy r a1 a2 a3 cv cx cy
    have hm := List.Nodup.map hu hnd
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hm
    obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hm
    have k := cn_ge G C hsc hfree W u X hX x p n5 fxp r a1 a2
    have hO := o5_1e G W 3 (u x) (u p) (u q) (u y) (u v) (huW x) (huW p) (huW q) (huW y) (CN G W (u x) (u p))
      (fun c hc => by obtain ⟨h1, h2, h3⟩ := (mem_CN G).1 hc; exact ⟨h1, h2, h3.symm⟩) (by omega)
      (bI_zero epq) (bI_zero eqy) (by nd4) (by
        intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> first | assumption | exact Ne.symm ‹_›) (huW v)
    exact hfree (p5pair G C hsc W (u v) (u x) (u y) hO (huW v) (huW x) (huW y) n1 n4 (bI_one fx) (bI_one fy)
      (X v) (X x) (X y) (hX v) (hX x) (hX y) cv cx cy)
  p51m := by
    intro v x y p q hnd fx fy exp fpq eqy r a1 a2 a3 cv cx cy
    have hm := List.Nodup.map hu hnd
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hm
    obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hm
    have k := cn_ge G C hsc hfree W u X hX p q n8 fpq r a1 a2
    have hO := o5_1m G W 3 (u x) (u p) (u q) (u y) (u v) (huW x) (huW p) (huW q) (huW y) (CN G W (u p) (u q))
      (fun c hc => by obtain ⟨h1, h2, h3⟩ := (mem_CN G).1 hc; exact ⟨h1, h2, h3.symm⟩) (by omega)
      (bI_zero exp) (bI_zero eqy) (by nd4) (by
        intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> first | assumption | exact Ne.symm ‹_›) (huW v)
    exact hfree (p5pair G C hsc W (u v) (u x) (u y) hO (huW v) (huW x) (huW y) n1 n4 (bI_one fx) (bI_one fy)
      (X v) (X x) (X y) (hX v) (hX x) (hX y) cv cx cy)
  p52 := by
    intro v x y p hnd fx fy fxp fpy r1 r2 a1 a2 a3 a4 a5 a6 cv cx cy
    have hm := List.Nodup.map hu hnd
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hm
    obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hm
    have k1 := cn_ge G C hsc hfree W u X hX x p n4 fxp r1 a1 a2
    have k2 := cn_ge G C hsc hfree W u X hX p y n6 fpy r2 a3 a4
    have hO := o5_2 G W 3 (u x) (u p) (u y) (u v) (huW x) (huW p) (huW y) (CN G W (u x) (u p)) (CN G W (u p) (u y))
      (fun c hc => by obtain ⟨h1, h2, h3⟩ := (mem_CN G).1 hc; exact ⟨h1, h2, h3.symm⟩)
      (fun c hc => by obtain ⟨h1, h2, h3⟩ := (mem_CN G).1 hc; exact ⟨h1, h2, h3.symm⟩) (by omega) (by omega)
      n4 n5 n6 (Ne.symm n1) (Ne.symm n2) (Ne.symm n3) (huW v)
    exact hfree (p5pair G C hsc W (u v) (u x) (u y) hO (huW v) (huW x) (huW y) n1 n3 (bI_one fx) (bI_one fy)
      (X v) (X x) (X y) (hX v) (hX x) (hX y) cv cx cy)
  p54 := by
    intro v x y p1 p2 p3 q1 q2 hnd hnd2 fx fy e1 e2 e3 e4 g1 g2 g3 cv cx cy
    have hm := List.Nodup.map hu hnd
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hm
    obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15⟩ := hm
    have hm2 := List.Nodup.map hu hnd2
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hm2
    obtain ⟨⟨m1, m2, m3, m4⟩, ⟨m5, m6, m7⟩, ⟨m8, m9⟩, m10⟩ := hm2
    have hO5 := o5_0 G W 3 (u x) (u p1) (u p2) (u p3) (u y) (u v) (huW x) (huW p1) (huW p2) (huW p3) (huW y)
      (bI_zero e1) (bI_zero e2) (bI_zero e3) (bI_zero e4) (by nd5) (by
        intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact Ne.symm ‹_›)
    have hO4 := o4_0 G W 3 (u x) (u q1) (u q2) (u y) (u v) (u v) (huW x) (huW q1) (huW q2) (huW y)
      (bI_zero g1) (bI_zero g2) (bI_zero g3) (by nd4) (by
        intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨by first | assumption | exact Ne.symm ‹_›,
          by first | assumption | exact Ne.symm ‹_›⟩)
    exact hfree (p5p4pair G C hsc W (u v) (u x) (u y) hO5 hO4 (huW v) (huW x) (huW y) n1 n5 (bI_one fx)
      (bI_one fy) (X v) (X x) (X y) (hX v) (hX x) (hX y) cv cx cy)
  p4e := by
    intro v1 v2 a1 a2 q1 q2 hnd ev ea f1 f2 g1 g2 g3 c1 c2 c3 c4 c5
    have hm := List.Nodup.map hu hnd
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hm
    obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15⟩ := hm
    have hO := o4_0 G W 2 (u a1) (u q1) (u q2) (u a2) (u v1) (u v2) (huW a1) (huW q1) (huW q2) (huW a2)
      (bI_zero g1) (bI_zero g2) (bI_zero g3) (by nd4) (by
        intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨by first | assumption | exact Ne.symm ‹_›,
          by first | assumption | exact Ne.symm ‹_›⟩)
    exact hfree (p4edge G C hsc W (u v1) (u v2) (u a1) (u a2) hO (huW v1) (huW v2) (huW a1) (huW a2) n1 n2 n5 n6
      n9 n12 (bI_zero ev) (bI_zero ea) (bI_one f1) (bI_one f2) (X v1) (X v2) (X a1) (X a2) (hX v1) (hX v2)
      (hX a1) (hX a2) c1 c2 c3 c4 c5)

end
end K4D9A
end

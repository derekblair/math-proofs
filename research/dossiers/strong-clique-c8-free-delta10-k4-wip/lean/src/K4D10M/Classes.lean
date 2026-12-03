module

public import K4D10M.K4P
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
K4D10M.Classes — SL in "either-or" form and the SL + K4P combination used by §M classes 3 and 4, (6,1) and the (5,·)
K4+K1 vectors (native, Neon review pending).
* `sl_or`: x ≁ y, X = some C-neighbours of x, Y = some C-neighbours of y. Without a C8, |X ∩ N(y)| ≥ |X| − 2 or
  |Y ∩ N(x)| ≥ |Y| − 2.
* `k4sl`: K4 {k_i}, v adjacent to none of them, X_i C-neighbours of k_i, X_v C-neighbours of v, all of size ≥ 5, and
  |N(v)| < Σ_i min(|X_i| − 2, |X_v| − 2). Then C8. (Class 4: min(7−2, 10−2) = 5, Σ = 20 > 10. Class 3: Σ ≥ 19 or 20 > 10.)
-/

@[expose] public section
namespace K4D10M
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V]

theorem sl_or (G C : SimpleGraph V) [DecidableRel G.Adj] (hsc : SC G C) (x y : V) (hxy : x ≠ y)
    (hn : ¬ G.Adj x y) (X Y : Finset V) (hX : ∀ a ∈ X, C.Adj x a) (hY : ∀ b ∈ Y, C.Adj y b)
    (hfree : ¬ cycleGraph 8 ⊑ G) :
    X.card - 2 ≤ (X.filter (G.Adj y)).card ∨ Y.card - 2 ≤ (Y.filter (G.Adj x)).card := by
  by_contra h
  push Not at h
  have e1 := Finset.card_filter_add_card_filter_not (s := X) (p := G.Adj y)
  have e2 := Finset.card_filter_add_card_filter_not (s := Y) (p := G.Adj x)
  refine hfree (sl G C hsc x y hxy hn (X.filter (fun a => ¬ G.Adj y a)) (Y.filter (fun b => ¬ G.Adj x b))
    (fun a ha => ?_) (fun b hb => ?_) (by omega) (by omega))
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    exact ⟨hX a h1, fun e => h2 e.symm⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
    exact ⟨hY b h1, fun e => h2 e.symm⟩

theorem k4sl (G C : SimpleGraph V) [DecidableRel G.Adj] [Fintype V] (hsc : SC G C) (k : Fin 4 → V)
    (hk : ∀ i j, i ≠ j → G.Adj (k i) (k j)) (v : V) (hv : ∀ i, ¬ G.Adj v (k i))
    (X : Fin 4 → Finset V) (Xv : Finset V) (hX : ∀ i, ∀ w ∈ X i, C.Adj (k i) w) (hXv : ∀ w ∈ Xv, C.Adj v w)
    (h5 : ∀ i, 5 ≤ (X i).card) (h5v : 5 ≤ Xv.card)
    (hsum : (G.neighborFinset v).card < ∑ i, min ((X i).card - 2) (Xv.card - 2)) : cycleGraph 8 ⊑ G := by
  by_contra hfree
  have hle := hsc.1
  have vk : ∀ j : Fin 4, k j ≠ v := by
    intro j e
    obtain ⟨j', hj'⟩ : ∃ j' : Fin 4, j' ≠ j := ⟨j + 1, succ_ne j⟩
    exact hv j' (e ▸ hk j j' hj'.symm)
  have hor : ∀ i, (X i).card - 2 ≤ ((X i).filter (G.Adj v)).card ∨
      Xv.card - 2 ≤ (Xv.filter (G.Adj (k i))).card := fun i =>
    sl_or G C hsc (k i) v (vk i) (fun h => hv i h.symm) (X i) Xv (hX i) hXv hfree
  let R : Fin 4 → Finset V := fun i =>
    if (X i).card - 2 ≤ ((X i).filter (G.Adj v)).card then (X i).filter (G.Adj v) else Xv.filter (G.Adj (k i))
  have hR : ∀ i, ∀ r ∈ R i, G.Adj (k i) r ∧ G.Adj v r := by
    intro i r hr
    simp only [R] at hr
    split_ifs at hr with h
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr; exact ⟨hle (hX i r h1), h2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr; exact ⟨h2, hle (hXv r h1)⟩
  have hRc : ∀ i, min ((X i).card - 2) (Xv.card - 2) ≤ (R i).card := by
    intro i
    simp only [R]
    split_ifs with h
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) ((hor i).resolve_left h)
  refine hfree (k4p G k hk v hv R hR (fun i => ?_) ?_)
  · have := hRc i; have := h5 i; omega
  · exact lt_of_lt_of_le hsum (Finset.sum_le_sum (fun i _ => hRc i))

/-- §M class 2 shape: K4 {k0, x, y, z}, v ~ k0 only; SL on (x, v), (y, v), (z, v) and K4P′. All X-sets avoid k0. -/
theorem k4psl' (G C : SimpleGraph V) [DecidableRel G.Adj] [Fintype V] (hsc : SC G C) (k0 x y z v : V)
    (h0x : G.Adj k0 x) (h0y : G.Adj k0 y) (h0z : G.Adj k0 z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz : G.Adj y z) (hv0 : G.Adj v k0) (hvx : ¬ G.Adj v x) (hvy : ¬ G.Adj v y) (hvz : ¬ G.Adj v z)
    (Xx Xy Xz Xv : Finset V) (hXx : ∀ w ∈ Xx, C.Adj x w ∧ w ≠ k0) (hXy : ∀ w ∈ Xy, C.Adj y w ∧ w ≠ k0)
    (hXz : ∀ w ∈ Xz, C.Adj z w ∧ w ≠ k0) (hXv : ∀ w ∈ Xv, C.Adj v w ∧ w ≠ k0)
    (h5x : 5 ≤ Xx.card) (h5z : 5 ≤ Xz.card) (h5v : 5 ≤ Xv.card)
    (hsum : (G.neighborFinset v).card < min (Xy.card - 2) (Xv.card - 2) + min (Xz.card - 2) (Xv.card - 2)) :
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
  exact hfree (k4p' G k0 x y z v h0x h0y h0z hxy hxz hyz hv0 hvx hvy hvz Rx Ry Rz hRx hRy hRz
    (by have := min_le_left (Xx.card - 2) (Xv.card - 2); omega)
    (by omega) (by omega))

end K4D10M
end

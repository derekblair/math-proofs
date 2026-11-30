module

public import D6.Core.Budget_A

/-!
# D6.Core.Swap01

Generic `(a1)` anchor-degree orientation (`deg_G(1) ≤ deg_G(0)`) on plain
`ReducedWitness` via swapping vertices `0 ↔ 1`, preserving `n'`, `r₀`, `k11_count`,
and any isomorphism-invariant graph property (including `C6Free`).
-/

namespace D6

open scoped Classical
open SimpleGraph

@[expose] public section

def swap01Perm (n : ℕ) (h0 : 0 < n) (h1 : 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, h0⟩ ⟨1, h1⟩

private lemma swap01Perm_symm (n : ℕ) (h0 : 0 < n) (h1 : 1 < n) :
    (swap01Perm n h0 h1).symm = swap01Perm n h0 h1 :=
  Equiv.symm_swap (⟨0, h0⟩ : Fin n) ⟨1, h1⟩

private lemma swap01Perm_zero (n : ℕ) (h0 : 0 < n) (h1 : 1 < n) :
    swap01Perm n h0 h1 ⟨0, h0⟩ = ⟨1, h1⟩ :=
  Equiv.swap_apply_left (⟨0, h0⟩ : Fin n) ⟨1, h1⟩

private lemma swap01Perm_one (n : ℕ) (h0 : 0 < n) (h1 : 1 < n) :
    swap01Perm n h0 h1 ⟨1, h1⟩ = ⟨0, h0⟩ :=
  Equiv.swap_apply_right (⟨0, h0⟩ : Fin n) ⟨1, h1⟩

private lemma swap01Perm_self (n : ℕ) (h0 : 0 < n) (h1 : 1 < n) (v : Fin n) :
    swap01Perm n h0 h1 (swap01Perm n h0 h1 v) = v :=
  Equiv.swap_apply_self (⟨0, h0⟩ : Fin n) ⟨1, h1⟩ v

private lemma swap01Perm_of_ge2 (n : ℕ) (h0 : 0 < n) (h1 : 1 < n)
    {v : Fin n} (hv : 2 ≤ v.1) :
    swap01Perm n h0 h1 v = v :=
  Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega))

private lemma swap01Perm_lt_iff {n r₀ : ℕ} (hr₀ : 2 ≤ r₀) (h0 : 0 < n) (h1 : 1 < n)
    (v : Fin n) :
    (swap01Perm n h0 h1 v).1 < r₀ ↔ v.1 < r₀ := by
  by_cases hv : 2 ≤ v.1
  · rw [swap01Perm_of_ge2 n h0 h1 hv]
  · by_cases hv0 : v.1 = 0
    · have hv_eq : v = ⟨0, h0⟩ := Fin.ext hv0
      rw [hv_eq, swap01Perm_zero]
      dsimp; omega
    · have hv_eq : v = ⟨1, h1⟩ := Fin.ext (by dsimp; omega)
      rw [hv_eq, swap01Perm_one]
      dsimp; omega

private lemma swap01Perm_C_mem_iff {n : ℕ} {C : Finset (Sym2 (Fin n))} (h0 : 0 < n) (h1 : 1 < n)
    (u v : Fin n) :
    s(u, v) ∈ C.image (Sym2.map (swap01Perm n h0 h1)) ↔
      s(swap01Perm n h0 h1 u, swap01Perm n h0 h1 v) ∈ C := by
  have he_inv := swap01Perm_self n h0 h1
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨f, hf, hfeq⟩
    induction f using Sym2.ind with
    | _ a b =>
      have hpair : s(swap01Perm n h0 h1 a, swap01Perm n h0 h1 b) = s(u, v) := by
        simpa [Sym2.map_mk] using hfeq
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [he_inv] using hf
      · simpa [he_inv, Sym2.eq_swap] using hf
  · intro h
    refine Finset.mem_image.mpr ⟨s(swap01Perm n h0 h1 u, swap01Perm n h0 h1 v), h, ?_⟩
    simp [Sym2.map_mk, he_inv]

noncomputable def swap01Witness {Δ T : ℕ} (w : ReducedWitness Δ T) : ReducedWitness Δ T :=
  let h0 : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let h1 : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let e : Equiv.Perm (Fin w.n') := swap01Perm w.n' h0 h1
  let G₁ : SimpleGraph (Fin w.n') := w.G'.comap e
  let C₁ : Finset (Sym2 (Fin w.n')) := w.C'.image (Sym2.map e)
  { n' := w.n'
    r₀ := w.r₀
    G' := G₁
    C' := C₁
    hr₀_ge := w.hr₀_ge
    hr₀_le_n' := w.hr₀_le_n'
    hr₀_le_two_Δ := w.hr₀_le_two_Δ
    hT_tight := w.hT_tight
    hT_bound := w.hT_bound
    hn'_bound := w.hn'_bound
    hhandshaking := w.hhandshaking
    hmaxDeg := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Nat.le_trans (le_of_eq ?_)
        (Nat.le_trans (le_of_eq (SimpleGraph.card_neighborFinset_eq_degree w.G' (e v))) (w.hmaxDeg (e v)))
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx ⊢
        exact hx
      · intro _ _ _ _ h
        exact e.injective h
      · intro y hy
        refine ⟨e y, ?_, swap01Perm_self w.n' h0 h1 y⟩
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        change w.G'.Adj (e v) (e (e y))
        rw [swap01Perm_self w.n' h0 h1 y]
        exact hy
    hclique := by
      have hcard : C₁.card = w.C'.card :=
        Finset.card_image_of_injective w.C' (Sym2.map.injective e.injective)
      refine ⟨by have := w.hclique.card_ge; omega, ?_, ?_⟩
      · intro f hf
        rcases Finset.mem_image.mp hf with ⟨f₀, hf₀, rfl⟩
        have hedge := w.hclique.subset_edges f₀ hf₀
        induction f₀ using Sym2.ind with
        | _ a b =>
          simpa [G₁, SimpleGraph.comap_adj, e, swap01Perm_self] using hedge
      · intro f₁ hf₁ f₂ hf₂
        rcases Finset.mem_image.mp hf₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hf₂ with ⟨a₂, ha₂, rfl⟩
        rcases w.hclique.pairwise_strong a₁ ha₁ a₂ ha₂ with ⟨u, v, hu, hv, huv⟩
        refine ⟨e u, e v, Sym2.mem_map.mpr ⟨u, hu, rfl⟩, Sym2.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
        rcases huv with rfl | hadj
        · exact Or.inl rfl
        · right
          simpa [G₁, SimpleGraph.comap_adj, e, swap01Perm_self] using hadj
    hseed_mem := by
      change s(⟨0, h0⟩, ⟨1, h1⟩) ∈ w.C'.image (Sym2.map e)
      rw [swap01Perm_C_mem_iff, swap01Perm_zero, swap01Perm_one]
      simpa [Sym2.eq_swap] using w.hseed_mem
    hR₀_in := by
      intro v hv2 hvlt
      have hev := swap01Perm_of_ge2 w.n' h0 h1 hv2
      rcases w.hR₀_in v hv2 hvlt with ha | hb
      · right
        change w.G'.Adj (e ⟨1, h1⟩) (e v)
        rw [swap01Perm_one, hev]
        exact ha
      · left
        change w.G'.Adj (e ⟨0, h0⟩) (e v)
        rw [swap01Perm_zero, hev]
        exact hb
    hR₀_out := by
      intro v hvge
      have hv2 : 2 ≤ v.1 := by have := w.hr₀_ge; omega
      have hev := swap01Perm_of_ge2 w.n' h0 h1 hv2
      have hno := w.hR₀_out v hvge
      constructor
      · intro hadj
        change w.G'.Adj (e ⟨0, h0⟩) (e v) at hadj
        rw [swap01Perm_zero, hev] at hadj
        exact hno.2 hadj
      · intro hadj
        change w.G'.Adj (e ⟨1, h1⟩) (e v) at hadj
        rw [swap01Perm_one, hev] at hadj
        exact hno.1 hadj
    hall_meet_R₀ := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨f₀, hf₀, rfl⟩
      rcases w.hall_meet_R₀ f₀ hf₀ with ⟨u, hu, hult⟩
      exact ⟨e u, Sym2.mem_map.mpr ⟨u, hu, rfl⟩, (swap01Perm_lt_iff w.hr₀_ge h0 h1 u).mpr hult⟩
    hvertex_min := by
      intro v
      rcases w.hvertex_min (e v) with ⟨f₀, hf₀, hv₀⟩
      exact ⟨Sym2.map e f₀, Finset.mem_image.mpr ⟨f₀, hf₀, rfl⟩,
        Sym2.mem_map.mpr ⟨e v, hv₀, swap01Perm_self w.n' h0 h1 v⟩⟩
    houtside_to_S := by
      intro o ho
      have ho2 : 2 ≤ o.1 := by have := w.hr₀_ge; omega
      have heo : e o = o := swap01Perm_of_ge2 w.n' h0 h1 ho2
      rcases w.houtside_to_S o ho with ⟨s, hs2, hslt, hso⟩
      have hes : e s = s := swap01Perm_of_ge2 w.n' h0 h1 hs2
      refine ⟨s, hs2, hslt, ?_⟩
      change s(s, o) ∈ w.C'.image (Sym2.map e)
      rw [swap01Perm_C_mem_iff, hes, heo]
      exact hso
    hmin_nbhd := by
      intro u v huv
      have huv' : s(e u, e v) ∈ w.C' := (swap01Perm_C_mem_iff h0 h1 u v).mp huv
      refine Nat.le_trans (w.hmin_nbhd (e u) (e v) huv') (le_of_eq ?_)
      refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
      · intro y hy
        refine Finset.mem_union.mpr ?_
        rcases Finset.mem_union.mp hy with hy0 | hy1
        · left
          rw [SimpleGraph.mem_neighborFinset] at hy0 ⊢
          change w.G'.Adj (e u) (e (e y))
          rw [swap01Perm_self w.n' h0 h1 y]
          exact hy0
        · right
          rw [SimpleGraph.mem_neighborFinset] at hy1 ⊢
          change w.G'.Adj (e v) (e (e y))
          rw [swap01Perm_self w.n' h0 h1 y]
          exact hy1
      · intro _ _ _ _ h
        exact e.injective h
      · intro x hx
        refine ⟨e x, ?_, swap01Perm_self w.n' h0 h1 x⟩
        simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset] at hx ⊢
        exact hx }

theorem swap01Witness_n' {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (swap01Witness w).n' = w.n' := rfl

theorem swap01Witness_r₀ {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (swap01Witness w).r₀ = w.r₀ := rfl

theorem swap01Witness_deg0 {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (swap01Witness w).G'.degree
      ⟨0, by have := (swap01Witness w).hr₀_ge; have := (swap01Witness w).hr₀_le_n'; omega⟩ =
    w.G'.degree ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ := by
  have h0 : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1 : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let e := swap01Perm w.n' h0 h1
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  change ((w.G'.comap e).neighborFinset ⟨0, h0⟩).card = (w.G'.neighborFinset ⟨1, h1⟩).card
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    change w.G'.Adj (e ⟨0, h0⟩) (e x) at hx
    rw [swap01Perm_zero] at hx
    exact hx
  · intro _ _ _ _ h
    exact e.injective h
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    refine ⟨e y, ?_, swap01Perm_self w.n' h0 h1 y⟩
    rw [SimpleGraph.mem_neighborFinset]
    change w.G'.Adj (e ⟨0, h0⟩) (e (e y))
    rw [swap01Perm_zero, swap01Perm_self]
    exact hy

theorem swap01Witness_deg1 {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (swap01Witness w).G'.degree
      ⟨1, by have := (swap01Witness w).hr₀_ge; have := (swap01Witness w).hr₀_le_n'; omega⟩ =
    w.G'.degree ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ := by
  have h0 : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1 : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let e := swap01Perm w.n' h0 h1
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  change ((w.G'.comap e).neighborFinset ⟨1, h1⟩).card = (w.G'.neighborFinset ⟨0, h0⟩).card
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    change w.G'.Adj (e ⟨1, h1⟩) (e x) at hx
    rw [swap01Perm_one] at hx
    exact hx
  · intro _ _ _ _ h
    exact e.injective h
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    refine ⟨e y, ?_, swap01Perm_self w.n' h0 h1 y⟩
    rw [SimpleGraph.mem_neighborFinset]
    change w.G'.Adj (e ⟨1, h1⟩) (e (e y))
    rw [swap01Perm_one, swap01Perm_self]
    exact hy

theorem swap01Witness_k11_count {Δ T : ℕ} (w : ReducedWitness Δ T) :
    k11_count (swap01Witness w) = k11_count w := by
  have h0 : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1 : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let e := swap01Perm w.n' h0 h1
  unfold k11_count
  change ((w.G'.comap e).neighborFinset ⟨0, h0⟩ ∩ (w.G'.comap e).neighborFinset ⟨1, h1⟩).card =
    (w.G'.neighborFinset ⟨0, h0⟩ ∩ w.G'.neighborFinset ⟨1, h1⟩).card
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hx0, hx1⟩
    rw [SimpleGraph.mem_neighborFinset] at hx0 hx1
    change w.G'.Adj (e ⟨0, h0⟩) (e x) at hx0
    change w.G'.Adj (e ⟨1, h1⟩) (e x) at hx1
    rw [swap01Perm_zero] at hx0
    rw [swap01Perm_one] at hx1
    exact Finset.mem_inter.mpr
      ⟨(w.G'.mem_neighborFinset ⟨0, h0⟩ (e x)).mpr hx1,
       (w.G'.mem_neighborFinset ⟨1, h1⟩ (e x)).mpr hx0⟩
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    rcases Finset.mem_inter.mp hy with ⟨hy0, hy1⟩
    rw [SimpleGraph.mem_neighborFinset] at hy0 hy1
    have he_inv := swap01Perm_self w.n' h0 h1 y
    refine ⟨e y, Finset.mem_inter.mpr ⟨?_, ?_⟩, he_inv⟩
    · rw [SimpleGraph.mem_neighborFinset]
      change w.G'.Adj (e ⟨0, h0⟩) (e (e y))
      rw [swap01Perm_zero, he_inv]
      exact hy1
    · rw [SimpleGraph.mem_neighborFinset]
      change w.G'.Adj (e ⟨1, h1⟩) (e (e y))
      rw [swap01Perm_one, he_inv]
      exact hy0

theorem swap01Witness_c6Free {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G') :
    C6Free (swap01Witness w).G' := by
  have h0 : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1 : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  exact C6Free.comap_equiv (swap01Perm w.n' h0 h1) hC6

noncomputable def orientAnchorDeg {Δ T : ℕ} (w : ReducedWitness Δ T) : ReducedWitness Δ T :=
  if w.G'.degree ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ <
     w.G'.degree ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
  then swap01Witness w
  else w

theorem orientAnchorDeg_spec {Δ T : ℕ} (w : ReducedWitness Δ T)
    (P : ∀ {W : Type}, SimpleGraph W → Prop)
    (hP : ∀ e : Equiv.Perm (Fin w.n'), P w.G' → P (w.G'.comap e))
    (hwP : P w.G') :
    let w' := orientAnchorDeg w
    w'.n' = w.n' ∧
    w'.r₀ = w.r₀ ∧
    k11_count w' = k11_count w ∧
    w'.G'.degree ⟨1, by have := w'.hr₀_ge; have := w'.hr₀_le_n'; omega⟩ ≤
      w'.G'.degree ⟨0, by have := w'.hr₀_ge; have := w'.hr₀_le_n'; omega⟩ ∧
    P w'.G' := by
  have h0 : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1 : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  by_cases hlt : w.G'.degree ⟨0, h0⟩ < w.G'.degree ⟨1, h1⟩
  · have hstep : ∀ u : ReducedWitness Δ T, u = swap01Witness w →
        u.n' = w.n' ∧ u.r₀ = w.r₀ ∧ k11_count u = k11_count w ∧
        u.G'.degree ⟨1, by have := u.hr₀_ge; have := u.hr₀_le_n'; omega⟩ ≤
          u.G'.degree ⟨0, by have := u.hr₀_ge; have := u.hr₀_le_n'; omega⟩ ∧
        P u.G' := by
      rintro u rfl
      refine ⟨swap01Witness_n' w, swap01Witness_r₀ w, swap01Witness_k11_count w, ?_, ?_⟩
      · rw [swap01Witness_deg0 w, swap01Witness_deg1 w]
        exact Nat.le_of_lt hlt
      · exact hP (swap01Perm w.n' h0 h1) hwP
    exact hstep (orientAnchorDeg w) (if_pos hlt)
  · have hstep : ∀ u : ReducedWitness Δ T, u = w →
        u.n' = w.n' ∧ u.r₀ = w.r₀ ∧ k11_count u = k11_count w ∧
        u.G'.degree ⟨1, by have := u.hr₀_ge; have := u.hr₀_le_n'; omega⟩ ≤
          u.G'.degree ⟨0, by have := u.hr₀_ge; have := u.hr₀_le_n'; omega⟩ ∧
        P u.G' := by
      rintro u rfl
      exact ⟨rfl, rfl, rfl, by omega, hwP⟩
    exact hstep (orientAnchorDeg w) (if_neg hlt)

theorem orientAnchorDeg_c6Free {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G') :
    C6Free (orientAnchorDeg w).G' := by
  have h0 : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1 : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  by_cases hlt : w.G'.degree ⟨0, h0⟩ < w.G'.degree ⟨1, h1⟩
  · have hu : orientAnchorDeg w = swap01Witness w := if_pos hlt
    rw [hu]
    exact swap01Witness_c6Free w hC6
  · have hu : orientAnchorDeg w = w := if_neg hlt
    rw [hu]
    exact hC6

end

end D6

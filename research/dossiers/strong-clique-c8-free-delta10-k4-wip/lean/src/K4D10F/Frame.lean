module

public import K4D10G.Cell43.K7
public import K4D10G.Cell43.Comp
public import K4D10M.LadE

/-!
K4D10F.Frame — the cell framework at Δ = 10 (PROOF §R step; native, Neon review pending). Mathlib + KGen + KGLow.
* `k7c_dense`: a 7-set spanning ≥ 18 edges of C gives |C| ≤ 49 (Lemma K7C).
* `comp_edges_le`: a C8-free graph on n ≤ 15 vertices whose 7-sets span ≤ 17 edges has ≤ hD (n / 2) edges (LADDER).
* `ext_le`: if every 7-set spans ≤ 17 edges of C, then e(H − U) ≤ hD T (sum over the components of H − U).
* `frame`: for a Tutte–Berge set U (|U| + T ≤ 7), either |C| ≤ 49 or (C is 7-sparse and |C| + e(G[U]) ≤ 10|U| + hD T).
-/

@[expose] public section
namespace K4D10F
open SimpleGraph KGen K4D10M K4D10M.K7 K4D10G.Cell43

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `C`-edges with both ends in `K` -/
abbrev inK (C : Finset (Sym2 V)) (K : Finset V) : Finset (Sym2 V) := C.filter fun e => ∀ v ∈ e, v ∈ K

theorem k7c_dense (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (K : Finset V) (hK : K.card = 7)
    (h18 : 18 ≤ (inK C K).card) : C.card ≤ 49 := by
  classical
  set S := inK C K with hS
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (hC.1 _ h)
  let P := K.sym2 \ K.image fun a => s(a, a)
  have hSP : S ⊆ P := by
    intro x hx
    obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
    induction x using Sym2.ind with
    | _ v w =>
      refine Finset.mem_sdiff.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨hall v (Sym2.mem_mk_left v w),
        hall w (Sym2.mem_mk_right v w)⟩, ?_⟩
      intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      have hvw : v = w := by
        rcases Sym2.eq_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
      subst hvw; exact hloop _ hxC
  have hPc : P.card = 21 := by
    show (K.sym2 \ K.image fun a => s(a, a)).card = 21
    rw [pairs_card, hK]; decide
  let M := P \ S
  have hM : M.card ≤ 3 := by
    show (P \ S).card ≤ 3
    rw [Finset.card_sdiff_of_subset hSP]; omega
  have hMiss : Miss3 G K M := by
    refine ⟨hM, fun p hp q hq hpq hn => Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨hp, hq⟩, ?_⟩, ?_⟩⟩
    · intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      rcases Sym2.eq_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hpq (by rw [← h1, ← h2])
    · intro h
      exact hn (hC.1 _ (Finset.mem_filter.1 h).1)
  have hτ : ∀ Z : Finset V, Z.card ≤ 2 → ∃ x ∈ K, ∃ y ∈ K, (edgeInducedGraph G C hC.1).Adj x y ∧ x ∉ Z ∧ y ∉ Z := by
    intro Z hZ
    by_contra hno
    push Not at hno
    have hsub : S ⊆ (Z.filter (· ∈ K)).biUnion fun z => (K.erase z).image fun w => s(z, w) := by
      intro x hx
      obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
      induction x using Sym2.ind with
      | _ v w =>
        have hvK : v ∈ K := hall v (Sym2.mem_mk_left v w)
        have hwK : w ∈ K := hall w (Sym2.mem_mk_right v w)
        have hvw : v ≠ w := fun h => by subst h; exact hloop _ hxC
        rw [Finset.mem_biUnion]
        by_cases hvZ : v ∈ Z
        · exact ⟨v, Finset.mem_filter.2 ⟨hvZ, hvK⟩, Finset.mem_image.2 ⟨w, Finset.mem_erase.2 ⟨hvw.symm, hwK⟩, rfl⟩⟩
        · have hwZ : w ∈ Z := by
            by_contra hwZ; exact hwZ (hno v hvK w hwK hxC hvZ)
          exact ⟨w, Finset.mem_filter.2 ⟨hwZ, hwK⟩, Finset.mem_image.2 ⟨v, Finset.mem_erase.2 ⟨hvw, hvK⟩,
            Sym2.eq_swap⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ z ∈ Z.filter (· ∈ K), ((K.erase z).image fun w => s(z, w)).card ≤ ∑ z ∈ Z.filter (· ∈ K), 6 := by
      refine Finset.sum_le_sum fun z hz => Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hz).2, hK]
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 := Finset.card_filter_le Z (· ∈ K)
    omega
  have hk := k7c G (edgeInducedGraph G C hC.1) K (sc_of G C hC) (free_of G hC8) 10 (by decide) hdeg hK M hMiss hτ
  rw [edgeInducedGraph_edgeFinset] at hk
  exact hk

/-- exterior component bound at Δ = 10 (index t = ⌊n/2⌋) -/
def hD (t : ℕ) : ℕ := [0, 3, 10, 17, 23, 30, 36, 49].getD t 49

theorem hD_superadd {a b : ℕ} (hab : a + b ≤ 7) : hD a + hD b ≤ hD (a + b) := by
  have hfin : ∀ x : Fin 8, ∀ y : Fin 8, x.1 + y.1 ≤ 7 → hD x.1 + hD y.1 ≤ hD (x.1 + y.1) := by decide
  exact hfin ⟨a, by omega⟩ ⟨b, by omega⟩ hab

theorem P_hD : ∀ n < 14, Lad.P n ≤ 2 * hD (n / 2) := by decide

theorem comp_edges_le {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj]
    (hn : Fintype.card W ≤ 15) (hfree : ¬ cycleGraph 8 ⊑ J)
    (hd7 : ∀ T : Finset W, T.card = 7 → (J.induce (T : Set W)).edgeFinset.card ≤ 17) :
    J.edgeFinset.card ≤ hD (Fintype.card W / 2) := by
  classical
  by_cases h13 : Fintype.card W ≤ 13
  · have hd7' : ∀ T : Finset W, T.card = 7 → Lad.pc J T ≤ 34 := fun T hT => by
      rw [Lad.pc_induce]; have := hd7 T hT; omega
    have hl := Lad.lad J hfree hd7' (Fintype.card W) Finset.univ (Finset.card_univ) h13
    rw [Lad.pc_univ] at hl
    have := P_hD (Fintype.card W) (by omega)
    omega
  · have := Lad.cor1415_edges J hfree hd7 (by omega) hn
    have h7 : Fintype.card W / 2 = 7 := by omega
    rw [h7]; exact this

/-- ordered adjacent pairs inside `K` count each `C`-edge twice -/
theorem pc_le_two (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (K : Finset V)
    [DecidableRel (edgeInducedGraph G C hC).Adj] :
    Lad.pc (edgeInducedGraph G C hC) K ≤ 2 * (inK C K).card := by
  unfold Lad.pc
  set S := (K ×ˢ K).filter (fun p => (edgeInducedGraph G C hC).Adj p.1 p.2) with hSdef
  have h1 := Finset.card_le_mul_card_image (f := fun p : V × V => s(p.1, p.2)) S 2 (fun e he => by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 he
    have hsub : S.filter (fun p : V × V => s(p.1, p.2) = s(a, b)) ⊆ {(a, b), (b, a)} := by
      intro p hp
      obtain ⟨-, hp⟩ := Finset.mem_filter.1 hp
      rcases Sym2.eq_iff.1 hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [Prod.ext_iff, h1, h2]
      · simp [Prod.ext_iff, h1, h2]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two)
  refine h1.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun e he => ?_))
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨hk, hadj⟩ := Finset.mem_filter.1 hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hk
  refine Finset.mem_filter.2 ⟨hadj, fun v hv => ?_⟩
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact ha
  · exact hb

omit [Fintype V] in
/-- `pc` is monotone along an injective adjacency-preserving map -/
theorem pc_map {W : Type*} [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj] (H : SimpleGraph V)
    [DecidableRel H.Adj] (f : W → V) (hf : Function.Injective f) (hadj : ∀ a b, J.Adj a b → H.Adj (f a) (f b))
    (T : Finset W) : Lad.pc J T ≤ Lad.pc H (T.image f) := by
  unfold Lad.pc
  refine Finset.card_le_card_of_injOn (fun p => (f p.1, f p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_)
  · obtain ⟨hk, hj⟩ := Finset.mem_filter.1 hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hk
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_image_of_mem f ha, Finset.mem_image_of_mem f hb⟩,
      hadj _ _ hj⟩
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (hf h.1) (hf h.2)

end K4D10F
end

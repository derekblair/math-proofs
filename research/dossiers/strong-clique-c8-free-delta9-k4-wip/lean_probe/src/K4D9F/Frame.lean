module

public import K4D10F.Ext

/-!
K4D9F.Frame — the cell framework at Δ = 9 (k = 4, bound 7(Δ − 3) = 42; phase B6; native, Neon review pending).
Reuses the Δ-free parts of K4D10F verbatim (Tutte–Berge, accounting `card_edgeFinset_add_inducedEdges_le_delGraph` with Δ as a
parameter, the exterior ladder `ext_le`/`hD`, `avoid_le_del`); only the degree bound changes:
* `k7c_dense9`: a 7-set spanning ≥ 18 edges of C gives |C| ≤ 42 (Lemma K7C, `K4D10M.k7c` at Δ = 9).
* `frame9`: for a Tutte–Berge set U, either |C| ≤ 42 or (C is 7-sparse and |C| + e(G[U]) ≤ 9|U| + hD T).
-/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10M K4D10M.K7 K4D10G.Cell43 K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem k7c_dense9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (K : Finset V) (hK : K.card = 7)
    (h18 : 18 ≤ (inK C K).card) : C.card ≤ 42 := by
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
  have hk := k7c G (edgeInducedGraph G C hC.1) K (sc_of G C hC) (free_of G hC8) 9 (by decide) hdeg hK M hMiss hτ
  rw [edgeInducedGraph_edgeFinset] at hk
  exact hk

/-- **Cell frame at Δ = 9.** -/
theorem frame9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 7) :
    C.card ≤ 42 ∨ ((∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) ∧
      C.card + (inducedEdges G U).card ≤ U.card * 9 + hD (compHalfSum (edgeInducedGraph G C hC.1) U)) := by
  by_cases hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17
  · right
    refine ⟨hsp, ?_⟩
    have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC.1 U 9 (fun x _ => hdeg x)
    have h2 := ext_le G hC8 C hC.1 U (by omega) (fun K hK => by convert hsp K hK)
    have h3 := avoid_le_del G C hC.1 U
    omega
  · left
    push Not at hsp
    obtain ⟨K, hK, h18⟩ := hsp
    exact k7c_dense9 G hC8 C hC hdeg K hK h18

end K4D9F
end

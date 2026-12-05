module

public import K4D9P.Cell43.Count

/-!
K4D9P.Cell43.K7 — the dense end of the (4,3) cell (bridge item B5; Δ = 9 port of K4D10G.Cell43.K7 for phase B1; native, Neon review pending).
`k7c_cell`: if the non-isolated part `W` of `H − U` has 7 vertices and carries `≥ 18` edges of `C`, then G[W] misses
`≤ 3` pairs and `C[W]` has no 2-vertex cover, so Lemma K7C (`K4D10M.k7c`) gives `|C| ≤ 7(Δ − 3) = 42`.
-/

@[expose] public section
namespace K4D9P.Cell43
open SimpleGraph KGen K4D9C K4D10M K4D9P K4D10M.K7

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pairs_card (K : Finset V) : (K.sym2 \ K.image fun a => s(a, a)).card = K.card.choose 2 := by
  have hd : K.image (fun a => s(a, a)) ⊆ K.sym2 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mk_mem_sym2_iff.2 ⟨ha, ha⟩
  rw [Finset.card_sdiff_of_subset hd, Finset.card_sym2,
    Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have : (K.card + 1).choose 2 = K.card + K.card.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

theorem k7c_cell (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V)
    (hW7 : (Wset C U).card = 7) (hE18 : 18 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card) : C.card ≤ 42 := by
  classical
  set K := Wset C U with hK
  set S := C.filter fun e => ∀ v ∈ e, v ∉ U with hS
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (hC.1 _ h)
  let P := K.sym2 \ K.image fun a => s(a, a)
  have hSP : S ⊆ P := by
    intro x hx
    obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
    induction x using Sym2.ind with
    | _ v w =>
      have hv := hall v (Sym2.mem_mk_left v w)
      have hw := hall w (Sym2.mem_mk_right v w)
      refine Finset.mem_sdiff.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨wset_cover C U v w hxC hv hw,
        wset_cover C U w v (by rw [Sym2.eq_swap]; exact hxC) hw hv⟩, ?_⟩
      intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      have hvw : v = w := by
        rcases Sym2.eq_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
      subst hvw; exact hloop _ hxC
  have hPc : P.card = 21 := by
    show (K.sym2 \ K.image fun a => s(a, a)).card = 21
    rw [pairs_card, hW7]; decide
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
        have hv := hall v (Sym2.mem_mk_left v w)
        have hw := hall w (Sym2.mem_mk_right v w)
        have hvK : v ∈ K := wset_cover C U v w hxC hv hw
        have hwK : w ∈ K := wset_cover C U w v (by rw [Sym2.eq_swap]; exact hxC) hw hv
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
      rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hz).2, hW7]
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 := Finset.card_filter_le Z (· ∈ K)
    omega
  have hk := k7c G (edgeInducedGraph G C hC.1) K (sc_of G C hC) (free_of G hC8) 9 (by decide) hdeg hW7 M hMiss hτ
  have he : (edgeInducedGraph G C hC.1).edgeFinset = C := by
    ext x; rw [SimpleGraph.mem_edgeFinset]
    induction x using Sym2.ind with
    | _ u v => rfl
  rw [he] at hk
  exact hk

end K4D9P.Cell43
end

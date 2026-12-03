module

public import K4D10F.Acct

/-!
K4D10F.Ext — exterior bound and the cell frame at Δ = 10 (PROOF §R step; native, Neon review pending).
-/

@[expose] public section
namespace K4D10F
open scoped Classical
open SimpleGraph KGen K4D10M K4D10G.Cell43

section
variable {V : Type*} [Fintype V]

theorem comp_bound (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (c : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent) (h15 : c.supp.ncard ≤ 15) :
    ((delGraph (edgeInducedGraph G C hC) U).induce c.supp).edgeFinset.card ≤ hD (c.supp.ncard / 2) := by
  set J := (delGraph (edgeInducedGraph G C hC) U).induce c.supp with hJ
  have hcard : Fintype.card c.supp = c.supp.ncard := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  let f : c.supp → V := fun x => x.1.1
  have hf : Function.Injective f := fun x y h => Subtype.ext (Subtype.ext h)
  have hadjC : ∀ a b : c.supp, J.Adj a b → s(f a, f b) ∈ C := fun a b h =>
    (del_adj G C hC U).1 (by simpa [hJ] using h)
  have hfree : ¬ cycleGraph 8 ⊑ J := by
    intro h
    have hJG : J ⊑ G := ⟨⟨⟨f, fun {a b} hab => G.mem_edgeSet.1 (hC _ (hadjC a b hab))⟩, hf⟩⟩
    exact free_of G hC8 (h.trans hJG)
  have hd7 : ∀ T : Finset c.supp, T.card = 7 → (J.induce (T : Set c.supp)).edgeFinset.card ≤ 17 := by
    intro T hT
    have h1 := Lad.pc_induce J T
    have h2 := pc_map J (edgeInducedGraph G C hC) f hf (fun a b h => hadjC a b h) T
    have h3 := pc_le_two G C hC (T.image f)
    have h4 := hsp (T.image f) (by rw [Finset.card_image_of_injective _ hf, hT])
    omega
  have := comp_edges_le J (by rw [hcard]; exact h15) hfree hd7
  rwa [hcard] at this

theorem sum_hD_le {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℕ) (h : ∑ c ∈ s, g c ≤ 7) :
    ∑ c ∈ s, hD (g c) ≤ hD (∑ c ∈ s, g c) := by
  induction s using Finset.induction_on with
  | empty => simp [hD]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at h ⊢
    rw [Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left (ih (by omega)) _) (hD_superadd h)

theorem ext_le (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hT : compHalfSum (edgeInducedGraph G C hC) U ≤ 7)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) :
    (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card ≤ hD (compHalfSum (edgeInducedGraph G C hC) U) := by
  have hTs : ∑ c : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent, c.supp.ncard / 2 =
      compHalfSum (edgeInducedGraph G C hC) U := rfl
  have hcb : ∀ c : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent,
      ((delGraph (edgeInducedGraph G C hC) U).induce c.supp).edgeFinset.card ≤ hD (c.supp.ncard / 2) := by
    intro c
    have hs := Finset.single_le_sum (f := fun c' : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent =>
      c'.supp.ncard / 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    have hs' : c.supp.ncard / 2 ≤ 7 := le_trans hs (hTs ▸ hT)
    exact comp_bound G hC8 C hC U hsp c (by omega)
  have h1 := card_edgeFinset_delGraph_eq_sum_components (edgeInducedGraph G C hC) U
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun c _ => hcb c
  have h3 := sum_hD_le Finset.univ (fun c : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent =>
    c.supp.ncard / 2) (hTs ▸ hT)
  rw [hTs] at h3
  omega

end

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Cell frame at Δ = 10.** For a Tutte–Berge set `U`, either `|C| ≤ 49` (a dense 7-set, Lemma K7C), or `C` is
7-sparse and `|C| + e(G[U]) ≤ 10|U| + hD T`. -/
theorem frame (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 7) :
    C.card ≤ 49 ∨ ((∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) ∧
      C.card + (inducedEdges G U).card ≤ U.card * 10 + hD (compHalfSum (edgeInducedGraph G C hC.1) U)) := by
  by_cases hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17
  · right
    refine ⟨hsp, ?_⟩
    have h1 := card_edgeFinset_add_inducedEdges_le_delGraph G C hC.1 U 10 (fun x _ => hdeg x)
    have h2 := ext_le G hC8 C hC.1 U (by omega) (fun K hK => by convert hsp K hK)
    have h3 := avoid_le_del G C hC.1 U
    omega
  · left
    push Not at hsp
    obtain ⟨K, hK, h18⟩ := hsp
    exact k7c_dense G hC8 C hC hdeg K hK h18

end K4D10F
end

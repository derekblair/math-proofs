module

public import K4D10F.MainC
public import K4D10M.Class15

/-!
K4D10F.Small — cells (4,2) and (5,0) at Δ = 10 (PROOF §C; native, Neon review pending).
Violation forces e(G[U]) = 0 and n_x = 10 on U; four vertices of U then form a 4-cycle of non-edges whose steps have
≥ 8 common outside neighbours (sharp lemma), which closes a C8.
-/

@[expose] public section
namespace K4D10F
open SimpleGraph KGen K4D10M K4D10G.Cell43

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `|C| ≤ |C inside U| + Σ_{x∈U} n_x + |C avoiding U|` -/
theorem acct3 (C : Finset (Sym2 V)) (U : Finset V) :
    C.card ≤ (inK C U).card + ∑ x ∈ U, (extNbrs C U x).card + (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by
  have hsub : C ⊆ inK C U ∪ (U.biUnion fun x => (extNbrs C U x).image fun w => s(x, w)) ∪
      C.filter fun e => ∀ v ∈ e, v ∉ U := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, fun v hv => ?_⟩))
        rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, ?_⟩))
        exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb, he⟩, rfl⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, hb, ?_⟩))
        exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, by rw [Sym2.eq_swap]; exact he⟩,
          Sym2.eq_swap⟩
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, fun v hv => ?_⟩)
        rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)) _
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => Finset.card_image_le)

theorem ext_le_deg (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (x : V) : (extNbrs C U x).card ≤ G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw => (G.mem_neighborFinset x w).2 (hC _ (Finset.mem_filter.1 hw).2.2)

theorem inK_le_induced (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) : (inK C U).card ≤ (inducedEdges G U).card :=
  Finset.card_le_card fun e he => Finset.mem_filter.2
    ⟨G.mem_edgeFinset.2 (hC _ (Finset.mem_filter.1 he).1), (Finset.mem_filter.1 he).2⟩

/-- four pairwise non-adjacent vertices of `U` with `n ≥ 6` close a C8 -/
theorem c4_close (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V) (x : Fin 4 → V) (hx : ∀ i, x i ∈ U)
    (hinj : Function.Injective x) (hna : ∀ i j, ¬ G.Adj (x i) (x j)) (hn : ∀ i, 6 ≤ (extNbrs C U (x i)).card) :
    False := by
  classical
  have hsc := sc_of G C hC
  have hfree := free_of G hC8
  set W := Finset.univ \ U with hW
  have hX : ∀ i, ∀ w ∈ extNbrs C U (x i), (edgeInducedGraph G C hC.1).Adj (x i) w ∧ w ∈ W := fun i w hw => by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
    exact ⟨h2, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h1⟩⟩
  have hcn : ∀ i j, i ≠ j → 4 ≤ (CN G W (x i) (x j)).card := fun i j hij => by
    rcases sl_cn G (edgeInducedGraph G C hC.1) hsc W (x i) (x j) (hinj.ne hij) (hna i j) _ _ (hX i) (hX j) hfree
      with h | h
    · have := hn i; omega
    · have := hn j; omega
  have hc : ∀ i j, ∀ r ∈ CN G W (x i) (x j), G.Adj (x i) r ∧ G.Adj (x j) r ∧ r ∉ U := fun i j r hr => by
    obtain ⟨h1, h2, h3⟩ := (mem_CN G).1 hr
    exact ⟨h2, h3, (Finset.mem_sdiff.1 h1).2⟩
  have c01 := hcn 0 1 (by decide); have c12 := hcn 1 2 (by decide)
  have c23 := hcn 2 3 (by decide); have c30 := hcn 3 0 (by decide)
  obtain ⟨r1, hr1⟩ := Finset.card_pos.1 (by omega : 0 < (CN G W (x 0) (x 1)).card)
  obtain ⟨r2, hr2, hr21⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {r1}) (t := CN G W (x 1) (x 2)) (by rw [Finset.card_singleton]; omega)
  obtain ⟨r3, hr3, hr3n⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {r1, r2}) (t := CN G W (x 2) (x 3)) (lt_of_le_of_lt Finset.card_le_two (by omega))
  obtain ⟨r4, hr4, hr4n⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {r1, r2, r3}) (t := CN G W (x 3) (x 0)) (lt_of_le_of_lt Finset.card_le_three (by omega))
  obtain ⟨a1, b1, u1⟩ := hc 0 1 r1 hr1
  obtain ⟨a2, b2, u2⟩ := hc 1 2 r2 hr2
  obtain ⟨a3, b3, u3⟩ := hc 2 3 r3 hr3
  obtain ⟨a4, b4, u4⟩ := hc 3 0 r4 hr4
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hr21 hr3n hr4n
  obtain ⟨hr31, hr32⟩ := hr3n
  obtain ⟨hr41, hr42, hr43⟩ := hr4n
  have e : ∀ {r : V} (i : Fin 4), r ∉ U → r ≠ x i := fun i hr h => hr (h ▸ hx i)
  have := e 0 u1; have := e 1 u1; have := e 2 u1; have := e 3 u1
  have := e 0 u2; have := e 1 u2; have := e 2 u2; have := e 3 u2
  have := e 0 u3; have := e 1 u3; have := e 2 u3; have := e 3 u3
  have := e 0 u4; have := e 1 u4; have := e 2 u4; have := e 3 u4
  have d01 : x 0 ≠ x 1 := hinj.ne (by decide); have d02 : x 0 ≠ x 2 := hinj.ne (by decide)
  have d03 : x 0 ≠ x 3 := hinj.ne (by decide); have d12 : x 1 ≠ x 2 := hinj.ne (by decide)
  have d13 : x 1 ≠ x 3 := hinj.ne (by decide); have d23 : x 2 ≠ x 3 := hinj.ne (by decide)
  refine hfree (c8_list G (x 0) r1 (x 1) r2 (x 2) r3 (x 3) r4 ?_ a1 b1.symm a2 b2.symm a3 b3.symm a4 b4.symm)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  repeat' apply And.intro
  all_goals first | assumption | exact Ne.symm ‹_› | exact not_false

theorem cell_U0 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (u t : ℕ) (hu : U.card = u)
    (h4 : 4 ≤ u) (ht : compHalfSum (edgeInducedGraph G C hC.1) U = t) (ht7 : t ≤ 7)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (hb : C.card + (inducedEdges G U).card ≤ u * 10 + hD t) (htight : u * 10 + hD t = 50) :
    C.card ≤ 49 := by
  by_contra hgt
  push Not at hgt
  have h1 := acct3 C U
  have h2 := inK_le_induced G C hC.1 U
  have h3 := (avoid_le_del G C hC.1 U).trans (ext_le G hC8 C hC.1 U (by omega) (fun K hK => by convert hsp K hK))
  rw [ht] at h3
  have h3' : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ hD t := by convert h3 <;> rfl
  clear h3
  have h0 : (inducedEdges G U).card = 0 := by omega
  have hle : ∀ x ∈ U, (extNbrs C U x).card ≤ 10 := fun x _ => (ext_le_deg G C hC.1 U x).trans (hdeg x)
  have hsum : U.card * 10 ≤ ∑ x ∈ U, (extNbrs C U x).card := by rw [hu]; omega
  have hall : ∀ x ∈ U, 10 ≤ (extNbrs C U x).card := by
    by_contra hne
    push Not at hne
    obtain ⟨y, hy, hlt⟩ := hne
    have := Finset.sum_lt_sum (f := fun x => (extNbrs C U x).card) (g := fun _ => 10) hle ⟨y, hy, hlt⟩
    simp only [Finset.sum_const, smul_eq_mul] at this
    omega
  obtain ⟨S, hSU, hS⟩ := Finset.exists_subset_card_eq (show 4 ≤ U.card by omega)
  let e : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  have hxU : ∀ i, (e i : V) ∈ U := fun i => hSU (e i).2
  refine c4_close G hC8 C hC U (fun i => e i) hxU (Subtype.val_injective.comp e.injective) (fun i j h => ?_)
    (fun i => (hall _ (hxU i)).trans' (by norm_num))
  have hmem : s((e i : V), (e j : V)) ∈ inducedEdges G U := Finset.mem_filter.2
    ⟨G.mem_edgeFinset.2 h, fun v hv => by rcases Sym2.mem_iff.1 hv with rfl | rfl <;> exact hxU _⟩
  rw [Finset.card_eq_zero.1 h0] at hmem
  simp at hmem

theorem cell42 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) : OpenCell G C hC 4 2 :=
  fun U hu ht hsp hb => cell_U0 G hC8 C hC hdeg U 4 2 hu le_rfl ht (by decide) hsp hb (by decide)

theorem cell50 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) : OpenCell G C hC 5 0 :=
  fun U hu ht hsp hb => cell_U0 G hC8 C hC hdeg U 5 0 hu (by norm_num) ht (by decide) hsp hb (by decide)

end K4D10F
end

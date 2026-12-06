module

public import K4D10W.Gen
public import K4D10M.LadU

/-!
K4D10F.Cell25 — **cell (2,5) at Δ = 10** (PROOF §D, §S `k6k6`; native, Neon review pending).
A violation forces e(H − U) ≥ 30 with T = 5. Per component, 2e ≤ Lad.P(n) (LADDER), and P(n) + 2 ≤ 12⌊n/2⌋ unless
n ∈ {1, 11}; so some component has 11 vertices and 30 edges, and `Lad.k6k6` makes its C-graph contain K6·K6 (blocks A, B,
cut vertex s with deg s = 10). A vertex outside A ∪ B seeing both A − s and B − s closes a C8; a C-edge xa from x ∈ U to
a ∉ A ∪ B (cover fact via strong cliqueness) closes a C8; so n_x ≤ 5 for both x ∈ U and |C| ≤ 5 + 5 + 30 = 40.
-/

@[expose] public section
namespace K4D10F
open SimpleGraph KGen K4D10M K4D10G.Cell43 K4D10W

section
open scoped Classical
variable {V : Type*} [Fintype V]

theorem P_half : ∀ n : Fin 12, 1 ≤ n.1 →
    Lad.P n.1 + 2 * min (n.1 / 2) 1 ≤ 12 * (n.1 / 2) + (if n.1 = 11 then 2 else 0) := by decide

theorem comp_P (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (c : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent) (h13 : c.supp.ncard ≤ 13) :
    2 * ((delGraph (edgeInducedGraph G C hC) U).induce c.supp).edgeFinset.card ≤ Lad.P c.supp.ncard := by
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
  have hd7 : ∀ T : Finset c.supp, T.card = 7 → Lad.pc J T ≤ 34 := by
    intro T hT
    have h2 := pc_map J (edgeInducedGraph G C hC) f hf (fun a b h => hadjC a b h) T
    have h3 := pc_le_two G C hC (T.image f)
    have h4 := hsp (T.image f) (by rw [Finset.card_image_of_injective _ hf, hT])
    omega
  have hl := Lad.lad J hfree hd7 (Fintype.card c.supp) Finset.univ Finset.card_univ (by omega)
  rw [Lad.pc_univ, hcard] at hl
  exact hl

/-- (2,5) exterior: an 11-vertex component whose C-graph contains K6·K6. -/
theorem comp25 (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (hT : compHalfSum (edgeInducedGraph G C hC) U = 5) (hE : 30 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card) :
    ∃ s : V, ∃ A B : Finset V, A.card = 6 ∧ B.card = 6 ∧ s ∈ A ∧ s ∈ B ∧ (∀ z ∈ A, z ∈ B → z = s) ∧
      (∀ a ∈ A, a ∉ U) ∧ (∀ b ∈ B, b ∉ U) ∧ (∀ p ∈ A, ∀ q ∈ A, p ≠ q → s(p, q) ∈ C) ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → s(p, q) ∈ C) := by
  set DD := delGraph (edgeInducedGraph G C hC) U with hDD
  have hEd : 30 ≤ ∑ c : DD.ConnectedComponent, (DD.induce c.supp).edgeFinset.card :=
    hE.trans ((avoid_le_del G C hC U).trans (card_edgeFinset_delGraph_eq_sum_components (edgeInducedGraph G C hC) U).le)
  have hTs : ∑ c : DD.ConnectedComponent, c.supp.ncard / 2 = 5 := hT
  have hle : ∀ c : DD.ConnectedComponent, c.supp.ncard ≤ 11 := fun c => by
    have := Finset.single_le_sum (f := fun c : DD.ConnectedComponent => c.supp.ncard / 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    try simp only at this
    omega
  have hpos : ∀ c : DD.ConnectedComponent, 1 ≤ c.supp.ncard := fun c => by
    obtain ⟨v, hv⟩ := Quot.exists_rep c
    have hmem : v ∈ c.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hv
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨v, hmem⟩
  have hP : ∀ c : DD.ConnectedComponent, 2 * (DD.induce c.supp).edgeFinset.card ≤ Lad.P c.supp.ncard :=
    fun c => comp_P G hC8 C hC U hsp c (by have := hle c; omega)
  have hPh : ∀ c : DD.ConnectedComponent, Lad.P c.supp.ncard + 2 * min (c.supp.ncard / 2) 1 ≤
      12 * (c.supp.ncard / 2) + (if c.supp.ncard = 11 then 2 else 0) := fun c =>
    P_half ⟨c.supp.ncard, by have := hle c; omega⟩ (hpos c)
  have h11 : ∃ c0 : DD.ConnectedComponent, c0.supp.ncard = 11 := by
    by_contra hno
    push Not at hno
    have hb : ∀ c : DD.ConnectedComponent, 2 * (DD.induce c.supp).edgeFinset.card + 2 * min (c.supp.ncard / 2) 1 ≤
        12 * (c.supp.ncard / 2) := fun c => by
      have h1 := hPh c
      rw [if_neg (hno c)] at h1
      have := hP c
      omega
    have hs := Finset.sum_le_sum (s := Finset.univ) fun c _ => hb c
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rw [hTs] at hs
    have hm : 1 ≤ ∑ c : DD.ConnectedComponent, min (c.supp.ncard / 2) 1 := by
      by_contra h0
      push Not at h0
      have hz := Finset.sum_eq_zero_iff.1 (Nat.lt_one_iff.1 h0)
      have : ∑ c : DD.ConnectedComponent, c.supp.ncard / 2 = 0 :=
        Finset.sum_eq_zero fun c hc => by have := hz c hc; omega
      omega
    omega
  obtain ⟨c0, hc0⟩ := h11
  have he0 : 30 ≤ (DD.induce c0.supp).edgeFinset.card := by
    have hr := Finset.add_sum_erase Finset.univ (fun c : DD.ConnectedComponent => (DD.induce c.supp).edgeFinset.card)
      (Finset.mem_univ c0)
    have hh := Finset.add_sum_erase Finset.univ (fun c : DD.ConnectedComponent => c.supp.ncard / 2)
      (Finset.mem_univ c0)
    try simp only at hr hh
    rw [hc0] at hh
    have hz : ∑ c ∈ Finset.univ.erase c0, (DD.induce c.supp).edgeFinset.card = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have h1 := Finset.single_le_sum (f := fun c : DD.ConnectedComponent => c.supp.ncard / 2)
        (fun _ _ => Nat.zero_le _) hc
      try simp only at h1
      have h2 := hPh c
      have h3 := hP c
      have h4 := hpos c
      have h5 : c.supp.ncard ≠ 11 := by omega
      rw [if_neg h5] at h2
      omega
    omega
  set J := DD.induce c0.supp with hJ
  have hcard : Fintype.card c0.supp = 11 := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hc0]
  let f : c0.supp → V := fun x => x.1.1
  have hf : Function.Injective f := fun x y h => Subtype.ext (Subtype.ext h)
  have hadjC : ∀ a b : c0.supp, J.Adj a b → s(f a, f b) ∈ C := fun a b h =>
    (del_adj G C hC U).1 h
  have hfree : ¬ cycleGraph 8 ⊑ J := by
    intro h
    have hJG : J ⊑ G := ⟨⟨⟨f, fun {a b} hab => G.mem_edgeSet.1 (hC _ (hadjC a b hab))⟩, hf⟩⟩
    exact free_of G hC8 (h.trans hJG)
  have hd7 : ∀ T : Finset c0.supp, T.card = 7 → (J.induce (T : Set c0.supp)).edgeFinset.card ≤ 17 := by
    intro T hT
    have h1 := Lad.pc_induce J T
    have h2 := pc_map J (edgeInducedGraph G C hC) f hf (fun a b h => hadjC a b h) T
    have h3 := pc_le_two G C hC (T.image f)
    have h4 := hsp (T.image f) (by rw [Finset.card_image_of_injective _ hf, hT])
    omega
  obtain ⟨v, A0, B0, hAB, -, hA, hB, cA, cB, -⟩ := Lad.k6k6 J hfree hd7 hcard he0
  have hvAB : v ∈ A0 ∩ B0 := by rw [hAB]; exact Finset.mem_singleton_self v
  let fe : c0.supp ↪ V := ⟨f, hf⟩
  refine ⟨f v, A0.map fe, B0.map fe, by rw [Finset.card_map, hA], by rw [Finset.card_map, hB],
    Finset.mem_map_of_mem fe (Finset.mem_inter.1 hvAB).1, Finset.mem_map_of_mem fe (Finset.mem_inter.1 hvAB).2,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz hz'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hz
    obtain ⟨b, hb, hba⟩ := Finset.mem_map.1 hz'
    have hba' : b = a := hf hba
    subst hba'
    have : b ∈ A0 ∩ B0 := Finset.mem_inter.2 ⟨ha, hb⟩
    rw [hAB, Finset.mem_singleton] at this
    rw [this]; rfl
  · intro z hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hz
    exact (del_mem G C hC U).1 a.1.2
  · intro z hz
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hz
    exact (del_mem G C hC U).1 a.1.2
  · intro p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hq
    exact hadjC a b (cA a ha b hb fun h => hpq (by rw [h]))
  · intro p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hq
    exact hadjC a b (cB a ha b hb fun h => hpq (by rw [h]))

end

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem pick2 (X : Finset V) (hX : 4 < X.card) (s p : V) :
    ∃ a ∈ X, ∃ b ∈ X, a ≠ s ∧ b ≠ s ∧ a ≠ p ∧ b ≠ p ∧ a ≠ b := by
  have h1 := Finset.pred_card_le_card_erase (s := X) (a := s)
  have h2 := Finset.pred_card_le_card_erase (s := X.erase s) (a := p)
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < ((X.erase s).erase p).card)
  have h3 := Finset.pred_card_le_card_erase (s := (X.erase s).erase p) (a := a)
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < (((X.erase s).erase p).erase a).card)
  simp only [Finset.mem_erase] at ha hb
  exact ⟨a, ha.2.2, b, hb.2.2.2, ha.2.1, hb.2.2.1, ha.1, hb.2.1, hb.1.symm⟩

/-- **Cell (2,5) at Δ = 10** (OpenCell form). -/
theorem cell25 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (hU : U.card = 2)
    (ht : compHalfSum (edgeInducedGraph G C hC.1) U = 5) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (hb0 : C.card + (inducedEdges G U).card ≤ 2 * 10 + hD 5) : C.card ≤ 49 := by
  by_contra hgt
  push Not at hgt
  have h3 := avoid_hD G hC8 C hC U 5 ht (by norm_num) hsp
  have hD5 : hD 5 = 30 := by decide
  rw [hD5] at h3 hb0
  have hA := acct3W C U
  have hI := inK_le_inducedW G C hC.1 U
  have hn : ∀ x, (extNbrs C U x).card ≤ 10 := fun x => (ext_le_degW G C hC.1 U x).trans (hdeg x)
  have hS := Finset.sum_le_card_nsmul U (fun x => (extNbrs C U x).card) 10 (fun x _ => hn x)
  rw [hU, smul_eq_mul] at hS
  have hE : 30 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by omega
  obtain ⟨s, A, B, hA6, hB6, hsA, hsB, hAB, hAU, hBU, cA, cB⟩ :=
    comp25 G hC8 C hC.1 U (fun K hK => by convert hsp K hK) ht (by convert hE)
  have hsc := sc_of G C hC
  have hfree := free_of G hC8
  have gA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → G.Adj p q := fun p hp q hq h => G.mem_edgeSet.1 (hC.1 _ (cA p hp q hq h))
  have gB : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → G.Adj p q := fun p hp q hq h => G.mem_edgeSet.1 (hC.1 _ (cB p hp q hq h))
  -- `s` is saturated inside `A ∪ B`
  have hsN : ∀ w, G.Adj s w → w ∈ A ∨ w ∈ B := by
    intro w hw
    by_contra hno
    push Not at hno
    have hsub : insert w ((A ∪ B).erase s) ⊆ G.neighborFinset s := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact (G.mem_neighborFinset _ _).2 hw
      · obtain ⟨hzs, hz⟩ := Finset.mem_erase.1 hz
        rcases Finset.mem_union.1 hz with h | h
        · exact (G.mem_neighborFinset _ _).2 (gA s hsA z h (Ne.symm hzs))
        · exact (G.mem_neighborFinset _ _).2 (gB s hsB z h (Ne.symm hzs))
    have hc := Finset.card_le_card hsub
    have hwn : w ∉ (A ∪ B).erase s := by simp [hno.1, hno.2]
    rw [Finset.card_insert_of_notMem hwn, Finset.card_erase_of_mem (Finset.mem_union_left _ hsA),
      G.card_neighborFinset_eq_degree] at hc
    have hi : A ∩ B = {s} := Finset.ext fun z => by
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h => hAB z h.1 h.2, by rintro rfl; exact ⟨hsA, hsB⟩⟩
    have hu := Finset.card_union_add_card_inter A B
    rw [hi, Finset.card_singleton] at hu
    have := hdeg s
    omega
  have hsx : ∀ w, w ∉ A → w ∉ B → ¬ G.Adj w s := fun w h1 h2 h => by
    rcases hsN w h.symm with h' | h' <;> contradiction
  have nm : ∀ {X : Finset V} {a b : V}, a ∈ X → b ∉ X → a ≠ b := fun ha hb h => hb (h ▸ ha)
  -- a vertex outside `A ∪ B` seeing both sides closes a C8
  have both : ∀ (X Y : Finset V), X.card = 6 → Y.card = 6 → s ∈ X → s ∈ Y → (∀ z ∈ X, z ∈ Y → z = s) →
      (∀ p ∈ X, ∀ q ∈ X, p ≠ q → G.Adj p q) → (∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → G.Adj p q) →
      ∀ z, z ∉ X → z ∉ Y → ∀ w, w ∉ X → w ∉ Y → G.Adj z w →
      ∀ p ∈ X, p ≠ s → ∀ q ∈ Y, q ≠ s → G.Adj z p → G.Adj w q → z = w ∨ False := by
    intro X Y hX hY hsX hsY hXY gX gY z hzX hzY w hwX hwY hzw p hp hps q hq hqs hzp hwq
    by_cases hzw' : z = w
    · exact Or.inl hzw'
    right
    obtain ⟨p2, hp2, p3, hp3, h2s, h3s, h2p, h3p, h23⟩ := pick2 X (by omega) s p
    obtain ⟨q2, hq2, q3, hq3, k2s, k3s, k2q, k3q, k23⟩ := pick2 Y (by omega) s q
    have cr : ∀ a ∈ X, ∀ b ∈ Y, a ≠ s → a ≠ b := fun a ha b hb has hab => has (hXY a ha (hab ▸ hb))
    have := nm hp hzX; have := nm hp2 hzX; have := nm hp3 hzX; have := nm hsX hzX
    have := nm hq hzY; have := nm hq2 hzY; have := nm hq3 hzY
    have := nm hp hwX; have := nm hp2 hwX; have := nm hp3 hwX; have := nm hsX hwX
    have := nm hq hwY; have := nm hq2 hwY; have := nm hq3 hwY
    have := cr p hp q hq hps; have := cr p hp q2 hq2 hps; have := cr p hp q3 hq3 hps
    have := cr p2 hp2 q hq h2s; have := cr p2 hp2 q2 hq2 h2s; have := cr p2 hp2 q3 hq3 h2s
    have := cr p3 hp3 q hq h3s; have := cr p3 hp3 q2 hq2 h3s; have := cr p3 hp3 q3 hq3 h3s
    -- cycle z p p2 p3 s q3 q w  (when z ≠ w) uses 8 vertices: z, p, p2, p3, s, q3, q, w
    refine hfree (c8_list G z p p2 p3 s q3 q w ?_ hzp (gX p hp p2 hp2 (Ne.symm h2p)) (gX p2 hp2 p3 hp3 h23)
      (gX p3 hp3 s hsX h3s) (gY s hsY q3 hq3 (Ne.symm k3s)) (gY q3 hq3 q hq k3q) hwq.symm hzw.symm)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | assumption | exact Ne.symm ‹_› | exact not_false
  have key : ∀ x ∈ U, (extNbrs C U x).card ≤ 5 := by
    intro x hxU
    have hxA : x ∉ A := fun h => hAU x h hxU
    have hxB : x ∉ B := fun h => hBU x h hxU
    -- x itself sees at most one side
    have one : ∀ (X Y : Finset V), X.card = 6 → Y.card = 6 → s ∈ X → s ∈ Y → (∀ z ∈ X, z ∈ Y → z = s) →
        (∀ p ∈ X, ∀ q ∈ X, p ≠ q → G.Adj p q) → (∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → G.Adj p q) →
        ∀ z, z ∉ X → z ∉ Y → ∀ p ∈ X, p ≠ s → ∀ q ∈ Y, q ≠ s → G.Adj z p → G.Adj z q → False := by
      intro X Y hX hY hsX hsY hXY gX gY z hzX hzY p hp hps q hq hqs hzp hzq
      obtain ⟨p2, hp2, p3, hp3, h2s, h3s, h2p, h3p, h23⟩ := pick2 X (by omega) s p
      obtain ⟨q2, hq2, q3, hq3, k2s, k3s, k2q, k3q, k23⟩ := pick2 Y (by omega) s q
      have cr : ∀ a ∈ X, ∀ b ∈ Y, a ≠ s → a ≠ b := fun a ha b hb has hab => has (hXY a ha (hab ▸ hb))
      have := nm hp hzX; have := nm hp2 hzX; have := nm hp3 hzX; have := nm hsX hzX
      have := nm hq hzY; have := nm hq2 hzY; have := nm hq3 hzY
      have := cr p hp q hq hps; have := cr p hp q2 hq2 hps; have := cr p hp q3 hq3 hps
      have := cr p2 hp2 q hq h2s; have := cr p2 hp2 q2 hq2 h2s; have := cr p2 hp2 q3 hq3 h2s
      have := cr p3 hp3 q hq h3s; have := cr p3 hp3 q2 hq2 h3s; have := cr p3 hp3 q3 hq3 h3s
      refine hfree (c8_list G z p p2 p3 s q2 q3 q ?_ hzp (gX p hp p2 hp2 (Ne.symm h2p)) (gX p2 hp2 p3 hp3 h23)
        (gX p3 hp3 s hsX h3s) (gY s hsY q2 hq2 (Ne.symm k2s)) (gY q2 hq2 q3 hq3 k23) (gY q3 hq3 q hq k3q) hzq.symm)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      repeat' apply And.intro
      all_goals first | assumption | exact Ne.symm ‹_› | exact not_false
    have hBA : ∀ z ∈ B, z ∈ A → z = s := fun z h1 h2 => hAB z h2 h1
    -- no C-neighbour of x outside A ∪ B
    have hin : ∀ a ∈ extNbrs C U x, a ∈ A ∨ a ∈ B := by
      intro a ha
      obtain ⟨-, haU, hxa⟩ := Finset.mem_filter.1 ha
      by_contra hno
      push Not at hno
      obtain ⟨haA, haB⟩ := hno
      have hxa' : G.Adj x a := G.mem_edgeSet.1 (hC.1 _ hxa)
      have cov : ∀ X : Finset V, (∀ p ∈ X, ∀ q ∈ X, p ≠ q → s(p, q) ∈ C) → s ∈ X → x ∉ X → a ∉ X →
          ∀ p ∈ X, p ≠ s → G.Adj x p ∨ G.Adj a p := by
        intro X cX hsX hxX haX p hp hps
        rcases hsc.2 x a p s hxa (cX p hp s hsX hps) with h | h | h | h | h | h | h | h
        · exact absurd hp (h ▸ hxX)
        · exact absurd hsX (h ▸ hxX)
        · exact absurd hp (h ▸ haX)
        · exact absurd hsX (h ▸ haX)
        · exact Or.inl h
        · exact absurd h (hsx x hxA hxB)
        · exact Or.inr h
        · exact absurd h (hsx a haA haB)
      have hxa2 : x ≠ a := fun h => haU (h ▸ hxU)
      -- the closing cycle: x sees p0 ∈ X − s, so a sees all of Y − s
      have close : ∀ (X Y : Finset V), X.card = 6 → Y.card = 6 → s ∈ X → s ∈ Y → (∀ z ∈ X, z ∈ Y → z = s) →
          (∀ p ∈ X, ∀ q ∈ X, p ≠ q → s(p, q) ∈ C) → (∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → s(p, q) ∈ C) →
          x ∉ X → x ∉ Y → a ∉ X → a ∉ Y → ∀ p ∈ X, p ≠ s → G.Adj x p → False := by
        intro X Y hX hY hsX hsY hXY cX cY hxX hxY haX haY p hp hps hxp
        have gX : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → G.Adj p q := fun p hp q hq h => G.mem_edgeSet.1 (hC.1 _ (cX p hp q hq h))
        have gY : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → G.Adj p q := fun p hp q hq h => G.mem_edgeSet.1 (hC.1 _ (cY p hp q hq h))
        obtain ⟨q, hq, -, -, hqs, -, -, -, -⟩ := pick2 Y (by omega) s s
        have hxq : ¬ G.Adj x q := fun h => one X Y hX hY hsX hsY hXY gX gY x hxX hxY p hp hps q hq hqs hxp h
        have haq : G.Adj a q := (cov Y cY hsY hxY haY q hq hqs).resolve_left hxq
        rcases both X Y hX hY hsX hsY hXY gX gY x hxX hxY a haX haY hxa' p hp hps q hq hqs hxp haq with h | h
        · exact hxa2 h
        · exact h
      obtain ⟨p0, hp0, -, -, hp0s, -, -, -, -⟩ := pick2 A (by omega) s s
      obtain ⟨q0, hq0, -, -, hq0s, -, -, -, -⟩ := pick2 B (by omega) s s
      rcases cov A cA hsA hxA haA p0 hp0 hp0s with h | h
      · exact close A B hA6 hB6 hsA hsB hAB cA cB hxA hxB haA haB p0 hp0 hp0s h
      · have gA' := gA; have gB' := gB
        have hnq : ∀ q ∈ B, q ≠ s → ¬ G.Adj a q := fun q hq hqs haq =>
          one A B hA6 hB6 hsA hsB hAB gA gB a haA haB p0 hp0 hp0s q hq hqs h haq
        have hxq0 : G.Adj x q0 := (cov B cB hsB hxB haB q0 hq0 hq0s).resolve_right (hnq q0 hq0 hq0s)
        exact close B A hB6 hA6 hsB hsA hBA cB cA hxB hxA haB haA q0 hq0 hq0s hxq0
    have hadj : ∀ a ∈ extNbrs C U x, G.Adj x a := fun a ha =>
      G.mem_edgeSet.1 (hC.1 _ (Finset.mem_filter.1 ha).2.2)
    by_cases hxp : ∃ p ∈ A, p ≠ s ∧ G.Adj x p
    · obtain ⟨p, hp, hps, hxp⟩ := hxp
      have hsub : extNbrs C U x ⊆ A.erase s := by
        intro a ha
        have hxa := hadj a ha
        have has : a ≠ s := fun h => hsx x hxA hxB (h ▸ hxa)
        rcases hin a ha with h | h
        · exact Finset.mem_erase.2 ⟨has, h⟩
        · exact (one A B hA6 hB6 hsA hsB hAB gA gB x hxA hxB p hp hps a h has hxp hxa).elim
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hsA] at this
      omega
    · push Not at hxp
      have hsub : extNbrs C U x ⊆ B.erase s := by
        intro a ha
        have hxa := hadj a ha
        have has : a ≠ s := fun h => hsx x hxA hxB (h ▸ hxa)
        rcases hin a ha with h | h
        · exact (hxp a h has hxa).elim
        · exact Finset.mem_erase.2 ⟨has, h⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hsB] at this
      omega
  have hS5 := Finset.sum_le_card_nsmul U (fun x => (extNbrs C U x).card) 5 key
  rw [hU, smul_eq_mul] at hS5
  omega

end K4D10F
end

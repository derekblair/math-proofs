module

public import K4D10V.A26
public import K4D10V.B05
public import K4D10M.Class15
public import K4D10M.LemmaQ
public import K4D10G.Cell43.Setup
public import K4D10G.Cell43.K7
public import KGLow.Staircase_Expand
public import KGLow.Step5Bipartite_Sharp
public import K4D10W.Gen
public import K4D10W.Close
public import Mathlib.Algebra.BigOperators.Fin

/-!
  `K4D10V.Graph`: **cell (5, 2) at Δ = 10** (PROOF §V, §Q; native, Neon review pending).
  Sort `U` by `n_x`, take non-edge indicators `bInd`; n_i ≤ 6 + d_F(i); |C| ≤ e(G[U]) + Σ n + e_out with e_out ≤ hD 2 = 10.
  * e_out ≥ 8: `comp52` gives a 5-set Q ⊇ all exterior C-edges with ≥ 8 of them, so Lemma Q (`LQ.lemmaQ`) applies;
    Σ n ≥ 30 + |F|; tree B (cycles + SDR, Lemma Q).
  * e_out ≤ 7: Σ n ≥ 33 + |F|; tree A (cycles + SDR, K4P, K4P′, and the residual F = K3, n = (8,8,8,6,6)).
    The residual is closed by `res_core`: then e_out = 7, X_a = X_b = X_c =: R (|R| = 8), R is independent, a vertex
    outside U ∪ R has ≤ 1 neighbour in R (else C8), and every exterior C-edge has exactly one end in R, so
    7 ≤ e_out ≤ |Q − R| ≤ 5.
-/

@[expose] public section
namespace K4D10V
open SimpleGraph KGen KGLow K4D10M K4D10G.Cell43 K4D10F

section
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- non-edge indicator on an enumeration `u`. -/
def bInd (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 5 → V) (i j : Fin 5) : ℕ :=
  if G.Adj (u i) (u j) then 0 else 1

theorem bInd_zero {G : SimpleGraph V} [DecidableRel G.Adj] {u : Fin 5 → V} {i j : Fin 5} :
    bInd G u i j = 0 ↔ G.Adj (u i) (u j) := by
  unfold bInd; split_ifs with h <;> simp [h]

theorem bInd_one {G : SimpleGraph V} [DecidableRel G.Adj] {u : Fin 5 → V} {i j : Fin 5} :
    bInd G u i j = 1 ↔ ¬ G.Adj (u i) (u j) := by
  unfold bInd; split_ifs with h <;> simp [h]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
  (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (u : Fin 5 → V)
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
  exact free_of G hC8 (K4D10W.k4psl2 G (edgeInducedGraph G C hC.1) (sc_of G C hC) (u k0) (u x) (u y) (u z) (u v)
    (A e0x) (A e0y) (A e0z) (A exy) (A exz) (A eyz) (A ev0) (N fx) (N fy) (N fz) _ _ _ _ (hk0 x) (hk0 y) (hk0 z)
    (hk0 v) cx cz cv (by omega))


end

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma edgeWeight_eq_one_add (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 5 → V) (a b : Fin 5) :
    KGLow.edgeWeight G u a b = 1 + bInd G u a b := by
  unfold KGLow.edgeWeight bInd; split_ifs <;> rfl

lemma bInd_eq_one_iff (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 5 → V) (i j : Fin 5) :
    bInd G u i j = 1 ↔ ¬ G.Adj (u i) (u j) := bInd_one

/-- `W50Closes` from `C₈`-freeness (weight-8 cycle + SDR ⇒ `C₈`). -/
theorem w50Closes_of_graph (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V)
    (u : Fin 5 → V) (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u) :
    W50Closes (bInd G u) (fun i => (extNbrs C U (u i)).card) := by
  intro L hL cyc hcyc eL hnd hlen hmem hcap
  let c : SimpleCycle 5 L := ⟨hL, cyc, hcyc⟩
  have hbsum : ∀ i : Fin L, bInd G u (cyc i) (cyc (succMod L (by omega) i)) =
      if i ∈ eL.toFinset then 1 else 0 := by
    intro i
    simp only [List.mem_toFinset]
    by_cases h : i ∈ eL
    · rw [if_pos h]; exact (hmem i).1 h
    · rw [if_neg h]
      have h' := (hmem i).not.1 h
      unfold bInd at h' ⊢; split_ifs at h' ⊢ <;> simp_all
  have hwt : cycWt (edgeWeight G u) c = 2 * 4 := by
    unfold cycWt
    simp only [edgeWeight_eq_one_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    have h2 : ∑ i : Fin L, bInd G u (c.f i) (c.f (succMod L (Nat.lt_of_lt_of_le (by decide) c.hL) i)) =
        eL.length := by
      rw [Finset.sum_congr rfl (fun i _ => hbsum i), Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, List.toFinset_card_of_nodup hnd]
      simp
    rw [h2]; omega
  refine hC8 (c2k_of_simpleCycle_2k_list G U (k := 4) (by decide) (by decide : 1 ≤ 5) u hu_mem hu_inj
    c hwt eL hnd (fun i => (hmem i).trans (bInd_eq_one_iff G u _ _)) ?_)
  intro t ht
  obtain ⟨hx3, hy3⟩ := hcap t ht
  dsimp only at hx3 hy3
  have hne : u (cyc eL[t]) ≠ u (cyc (succMod L (by omega) eL[t])) := fun h =>
    succMod_ne (by omega) eL[t] (hcyc (hu_inj h)).symm
  have hnadj : ¬ G.Adj (u (cyc eL[t])) (u (cyc (succMod L (by omega) eL[t]))) :=
    (bInd_eq_one_iff G u _ _).1 ((hmem _).1 (List.getElem_mem ht))
  have hsh := common_neighbors_ge_of_nonadj_sharp (by decide : 3 ≤ 4) hC8 hC
    (hu_mem (cyc eL[t])) (hu_mem (cyc (succMod L (by omega) eL[t]))) hne hnadj
    (A_x := extNbrs C U (u (cyc eL[t]))) (A_y := extNbrs C U (u (cyc (succMod L (by omega) eL[t]))))
    (Finset.disjoint_left.mpr fun a ha => (Finset.mem_filter.mp ha).2.1)
    (Finset.disjoint_left.mpr fun a ha => (Finset.mem_filter.mp ha).2.1)
    (fun a ha => (Finset.mem_filter.mp ha).2.2) (fun a ha => (Finset.mem_filter.mp ha).2.2)
  have hmin := le_min hx3 hy3
  change t + 1 ≤ ((G.neighborFinset (u (cyc eL[t])) ∩
    G.neighborFinset (u (cyc (succMod L (by omega) eL[t])))) \ U).card
  omega



theorem degU (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : Fin 5 → V) (hu_inj : Function.Injective u)
    (hUimg : Finset.univ.image u = U) (i : Fin 5) :
    (U.filter (G.Adj (u i))).card + ∑ j, bInd G u i j = 5 := by
  have h1 : U.filter (G.Adj (u i)) = (Finset.univ.filter fun j => G.Adj (u i) (u j)).image u := by
    rw [← hUimg, Finset.filter_image]
  have h2 : ∑ j, bInd G u i j = (Finset.univ.filter fun j => ¬ G.Adj (u i) (u j)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold bInd; split_ifs <;> simp_all
  rw [h1, Finset.card_image_of_injective _ hu_inj, h2, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fin]



section
open scoped Classical
variable {V : Type*} [Fintype V]

/-- (5,2) exterior: ≥ 7 exterior C-edges force a 5-vertex component containing all of them. -/
theorem comp52 (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)
    (hT : compHalfSum (edgeInducedGraph G C hC) U = 2) (hE : 7 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card) :
    ∃ Q : Finset V, Q.card = 5 ∧ (∀ q ∈ Q, q ∉ U) ∧ ∀ e ∈ C, (∀ v ∈ e, v ∉ U) → ∀ v ∈ e, v ∈ Q := by
  set DD := delGraph (edgeInducedGraph G C hC) U with hDD
  have hEd : 7 ≤ ∑ c : DD.ConnectedComponent, (DD.induce c.supp).edgeFinset.card :=
    hE.trans ((avoid_le_del G C hC U).trans (card_edgeFinset_delGraph_eq_sum_components (edgeInducedGraph G C hC) U).le)
  have hTs : ∑ c : DD.ConnectedComponent, c.supp.ncard / 2 = 2 := hT
  have htle : ∀ c : DD.ConnectedComponent, c.supp.ncard / 2 ≤ 2 := fun c => by
    have := Finset.single_le_sum (f := fun c : DD.ConnectedComponent => c.supp.ncard / 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    try simp only at this
    omega
  have hec : ∀ c : DD.ConnectedComponent, (DD.induce c.supp).edgeFinset.card ≤
      (c.supp.ncard / 2) * (2 * (c.supp.ncard / 2) + 1) := fun c =>
    (ec_le_choose G C hC U c).trans (choose_two_le_half _)
  have hzero : ∀ c : DD.ConnectedComponent, c.supp.ncard / 2 = 0 → (DD.induce c.supp).edgeFinset.card = 0 := by
    intro c h; have := hec c; rw [h] at this; omega
  by_cases h2 : ∃ c0 : DD.ConnectedComponent, c0.supp.ncard / 2 = 2
  · obtain ⟨c0, hc0⟩ := h2
    have hrest := Finset.add_sum_erase Finset.univ (fun c : DD.ConnectedComponent => c.supp.ncard / 2)
      (Finset.mem_univ c0)
    try simp only at hrest
    have hz : ∀ c ∈ Finset.univ.erase c0, c.supp.ncard / 2 = 0 := fun c hc => by
      have := Finset.single_le_sum (f := fun c : DD.ConnectedComponent => c.supp.ncard / 2)
        (fun _ _ => Nat.zero_le _) hc
      try simp only at this
      omega
    have he0 := Finset.add_sum_erase Finset.univ (fun c : DD.ConnectedComponent => (DD.induce c.supp).edgeFinset.card)
      (Finset.mem_univ c0)
    try simp only at he0
    have he1 : ∑ c ∈ Finset.univ.erase c0, (DD.induce c.supp).edgeFinset.card = 0 :=
      Finset.sum_eq_zero fun c hc => hzero c (hz c hc)
    have hb0 : (DD.induce c0.supp).edgeFinset.card ≤ c0.supp.ncard.choose 2 := ec_le_choose G C hC U c0
    have hn5 : c0.supp.ncard = 5 := by
      have : c0.supp.ncard = 4 ∨ c0.supp.ncard = 5 := by omega
      rcases this with h | h
      · rw [h, show Nat.choose 4 2 = 6 from rfl] at hb0; omega
      · exact h
    refine ⟨cset G C hC U c0, by rw [cset_card, hn5], fun q hq => ?_, ?_⟩
    · obtain ⟨hv, -⟩ := (Finset.mem_filter.1 hq).2
      exact (del_mem G C hC U).1 hv
    · intro e he heU v hv
      induction e using Sym2.ind with
      | _ a b =>
        have haU := heU a (Sym2.mem_mk_left a b)
        have hbU := heU b (Sym2.mem_mk_right a b)
        have ha' := (del_mem G C hC U).2 haU
        have hb' := (del_mem G C hC U).2 hbU
        have hadj : DD.Adj ⟨a, ha'⟩ ⟨b, hb'⟩ := (del_adj G C hC U).2 he
        have hp : 1 ≤ (DD.induce (DD.connectedComponentMk ⟨a, ha'⟩).supp).edgeFinset.card := ec_pos G C hC U hadj
        have hcomp : DD.connectedComponentMk ⟨a, ha'⟩ = c0 := by
          by_contra hne
          have h0 := hzero (DD.connectedComponentMk ⟨a, ha'⟩) (hz _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩))
          omega
        have hcomp' : DD.connectedComponentMk ⟨b, hb'⟩ = c0 := by
          rw [← hcomp]; exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha', by rw [ConnectedComponent.mem_supp_iff]; exact hcomp⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb', by rw [ConnectedComponent.mem_supp_iff]; exact hcomp'⟩
  · exfalso
    push Not at h2
    have hb : ∀ c : DD.ConnectedComponent, (DD.induce c.supp).edgeFinset.card ≤ 3 * (c.supp.ncard / 2) := fun c => by
      have hA := hec c; have hB := htle c; have hC2 := h2 c
      have h01 : c.supp.ncard / 2 = 0 ∨ c.supp.ncard / 2 = 1 := by omega
      rcases h01 with h | h <;> rw [h] at hA ⊢ <;> omega
    have hs := Finset.sum_le_sum (s := Finset.univ) fun c _ => hb c
    rw [← Finset.mul_sum, hTs] at hs
    omega

end

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma Q in the (5,2) setting: a 5-set Q outside U spanning ≥ 8 C-edges. -/
theorem lq_of (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V) (u : Fin 5 → V) (hu_mem : ∀ i, u i ∈ U)
    (hu_inj : Function.Injective u) (Q : Finset V) (hQ5 : Q.card = 5) (hQU : ∀ q ∈ Q, q ∉ U)
    (h8 : 8 ≤ (inK C Q).card) : LQCl (bInd G u) (fun i => (extNbrs C U (u i)).card) := by
  intro x y z hnd exy eyz cx cz
  beta_reduce at *
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (hC.1 _ h)
  set S := inK C Q with hS
  let P := Q.sym2 \ Q.image fun a => s(a, a)
  have hSP : S ⊆ P := by
    intro f hf
    obtain ⟨hfC, hall⟩ := Finset.mem_filter.1 hf
    induction f using Sym2.ind with
    | _ v w =>
      refine Finset.mem_sdiff.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨hall v (Sym2.mem_mk_left v w),
        hall w (Sym2.mem_mk_right v w)⟩, ?_⟩
      intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      have hvw : v = w := by
        rcases Sym2.eq_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
      subst hvw; exact hloop _ hfC
  have hPc : P.card = 10 := by
    show (Q.sym2 \ Q.image fun a => s(a, a)).card = 10
    rw [pairs_card, hQ5]; decide
  have hM : K4D10M.LQ.Miss (edgeInducedGraph G C hC.1) Q (P \ S) := by
    refine ⟨?_, fun p hp q hq hpq hn => Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨hp, hq⟩, ?_⟩, ?_⟩⟩
    · rw [Finset.card_sdiff_of_subset hSP]; omega
    · intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      rcases Sym2.eq_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hpq (by rw [← h1, ← h2])
    · intro h
      exact hn (Finset.mem_filter.1 h).1
  have hA : ∀ {i j}, bInd G u i j = 0 → G.Adj (u i) (u j) := fun h => bInd_zero.1 h
  have hxyz : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at hnd
    exact ⟨hnd.1.1, hnd.1.2, hnd.2.1⟩
  set W := (Finset.univ \ U) \ Q with hW
  have hX : ∀ t, ∀ w ∈ extNbrs C U (u t), (edgeInducedGraph G C hC.1).Adj (u t) w ∧ (w ∈ Q ∨ w ∈ W) := by
    intro t w hw
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
    refine ⟨h2, ?_⟩
    by_cases hq : w ∈ Q
    · exact Or.inl hq
    · exact Or.inr (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h1⟩, hq⟩)
  have nQ : ∀ t, u t ∉ Q := fun t h => hQU _ h (hu_mem t)
  have nW : ∀ t, u t ∉ W := fun t h => (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h).1).2 (hu_mem t)
  exact free_of G hC8 (K4D10M.LQ.lemmaQ G (edgeInducedGraph G C hC.1) Q (sc_of G C hC) hQ5 (P \ S) hM W
    (Finset.disjoint_left.2 fun q hq hqW => (Finset.mem_sdiff.1 hqW).2 hq) (u x) (u y) (u z) (nQ x) (nQ y) (nQ z)
    (nW x) (nW y) (nW z) (hA exy) (hA eyz) (hu_inj.ne hxyz.2.1) _ _ (hX x) cx (hX z) cz)

/-- the (5,2) residual: F = K3 on {a, b, c}, n_a, n_b, n_c ≥ 8, ≥ 7 exterior C-edges inside a 5-set Q. -/
theorem res_core (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (a b c d e : V)
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) (he : e ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e)
    (nab : ¬ G.Adj a b) (nac : ¬ G.Adj a c) (nbc : ¬ G.Adj b c)
    (ad : G.Adj a d) (ae : G.Adj a e) (bd : G.Adj b d) (be : G.Adj b e) (cd : G.Adj c d) (ce : G.Adj c e)
    (de : G.Adj d e)
    (h8a : 8 ≤ (extNbrs C U a).card) (h8b : 8 ≤ (extNbrs C U b).card) (h8c : 8 ≤ (extNbrs C U c).card)
    (Q : Finset V) (hQ5 : Q.card = 5) (hQU : ∀ q ∈ Q, q ∉ U) (hQ : ∀ f ∈ C, (∀ v ∈ f, v ∉ U) → ∀ v ∈ f, v ∈ Q)
    (h7 : 7 ≤ (C.filter fun f => ∀ v ∈ f, v ∉ U).card) : False := by
  have hsc := sc_of G C hC
  have hfree := free_of G hC8
  have mX : ∀ {v w : V}, w ∈ extNbrs C U v ↔ w ∉ U ∧ s(v, w) ∈ C := fun {v w} => by
    unfold extNbrs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have gX : ∀ {v w : V}, w ∈ extNbrs C U v → G.Adj v w := fun h => G.mem_edgeSet.1 (hC.1 _ (mX.1 h).2)
  have uX : ∀ {v w : V}, w ∈ extNbrs C U v → w ∉ U := fun h => (mX.1 h).1
  have nmU : ∀ {p q : V}, p ∈ U → q ∉ U → p ≠ q := fun hp hq h => hq (h ▸ hp)
  have sat : ∀ v, G.Adj v d → G.Adj v e → 8 ≤ (extNbrs C U v).card →
      (∀ w, G.Adj v w → w = d ∨ w = e ∨ w ∈ extNbrs C U v) ∧ (extNbrs C U v).card ≤ 8 := by
    intro v hvd hve h8
    have hdX : d ∉ extNbrs C U v := fun h => uX h hd
    have heX : e ∉ extNbrs C U v := fun h => uX h he
    have hsub : insert d (insert e (extNbrs C U v)) ⊆ G.neighborFinset v := by
      intro w hw
      rw [G.mem_neighborFinset]
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hvd
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hve
      exact gX hw
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hde, hdX]), Finset.card_insert_of_notMem heX,
      G.card_neighborFinset_eq_degree] at hc
    have := hdeg v
    refine ⟨fun w hw => ?_, by omega⟩
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2, h3⟩ := hno
    have hsub' : insert w (insert d (insert e (extNbrs C U v))) ⊆ G.neighborFinset v := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact (G.mem_neighborFinset _ _).2 hw
      · exact hsub hz
    have hc' := Finset.card_le_card hsub'
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]), Finset.card_insert_of_notMem (by simp [hde, hdX]),
      Finset.card_insert_of_notMem heX, G.card_neighborFinset_eq_degree] at hc'
    omega
  obtain ⟨sa, ca⟩ := sat a ad ae h8a
  obtain ⟨sb, cb⟩ := sat b bd be h8b
  obtain ⟨sc, cc⟩ := sat c cd ce h8c
  have eqX : ∀ x y z : V, x ∈ U → y ∈ U → z ∈ U → x ≠ y → y ≠ z → x ≠ z → x ≠ d → x ≠ e → y ≠ d → y ≠ e →
      z ≠ d → z ≠ e → ¬ G.Adj x y → ¬ G.Adj y z → G.Adj z e → G.Adj d x →
      (∀ w, G.Adj x w → w = d ∨ w = e ∨ w ∈ extNbrs C U x) → (∀ w, G.Adj y w → w = d ∨ w = e ∨ w ∈ extNbrs C U y) →
      (extNbrs C U x).card = 8 → (extNbrs C U y).card = 8 → 8 ≤ (extNbrs C U z).card →
      extNbrs C U x ⊆ extNbrs C U y := by
    intro x y z hx hy hz hxy hyz hxz hxd hxe hyd hye hzd hze nxy nyz aze adx sx sy cx cy cz w hw
    by_contra hwy
    obtain ⟨w', hw'y, hw'x⟩ : ∃ w' ∈ extNbrs C U y, w' ∉ extNbrs C U x := by
      by_contra hno
      push Not at hno
      have hsub : extNbrs C U y ⊆ (extNbrs C U x).erase w := fun t ht =>
        Finset.mem_erase.2 ⟨fun h => hwy (h ▸ ht), hno t ht⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw] at this
      omega
    have hwU := uX hw
    have hw'U := uX hw'y
    have nxw' : ¬ G.Adj x w' := fun h => by
      rcases sx w' h with h | h | h
      · exact hw'U (h ▸ hd)
      · exact hw'U (h ▸ he)
      · exact hw'x h
    have nyw : ¬ G.Adj y w := fun h => by
      rcases sy w h with h | h | h
      · exact hwU (h ▸ hd)
      · exact hwU (h ▸ he)
      · exact hwy h
    have hww' : w ≠ w' := fun h => hwy (h ▸ hw'y)
    have aww' : G.Adj w w' := by
      rcases hsc.2 x w y w' (mX.1 hw).2 (mX.1 hw'y).2 with h | h | h | h | h | h | h | h
      · exact absurd h hxy
      · exact (hw'U (h ▸ hx)).elim
      · exact (hwU (h ▸ hy)).elim
      · exact absurd h hww'
      · exact absurd h nxy
      · exact absurd h nxw'
      · exact absurd h.symm nyw
      · exact h
    have hcn := sl_cn G (edgeInducedGraph G C hC.1) hsc (Finset.univ \ U) y z hyz nyz (extNbrs C U y) (extNbrs C U z)
      (fun v hv => ⟨(mX.1 hv).2, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, uX hv⟩⟩)
      (fun v hv => ⟨(mX.1 hv).2, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, uX hv⟩⟩) hfree
    have h6 : 6 ≤ (CN G (Finset.univ \ U) y z).card := by rcases hcn with h | h <;> omega
    obtain ⟨r, hr, hrw'⟩ := Finset.exists_mem_ne (by omega : 1 < (CN G (Finset.univ \ U) y z).card) w'
    obtain ⟨hrW, ayr, azr⟩ := (mem_CN G).1 hr
    have hrU : r ∉ U := (Finset.mem_sdiff.1 hrW).2
    have hrw : r ≠ w := fun h => nyw (h ▸ ayr)
    have := nmU hx hwU; have := nmU hx hw'U; have := nmU hx hrU
    have := nmU hy hwU; have := nmU hy hw'U; have := nmU hy hrU
    have := nmU hz hwU; have := nmU hz hw'U; have := nmU hz hrU
    have := nmU he hwU; have := nmU he hw'U; have := nmU he hrU
    have := nmU hd hwU; have := nmU hd hw'U; have := nmU hd hrU
    refine hfree (c8_list G x w w' y r z e d ?_ (gX hw) aww' (gX hw'y).symm ayr azr.symm aze de.symm adx)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | assumption | exact Ne.symm ‹_› | exact not_false
  have e8a : (extNbrs C U a).card = 8 := by omega
  have e8b : (extNbrs C U b).card = 8 := by omega
  have e8c : (extNbrs C U c).card = 8 := by omega
  have nba : ¬ G.Adj b a := fun h => nab h.symm
  have nca : ¬ G.Adj c a := fun h => nac h.symm
  have ncb : ¬ G.Adj c b := fun h => nbc h.symm
  have Xab := eqX a b c ha hb hc hab hbc hac had hae hbd hbe hcd hce nab nbc ce ad.symm sa sb e8a e8b h8c
  have Xba := eqX b a c hb ha hc hab.symm hac hbc hbd hbe had hae hcd hce nba nac ce bd.symm sb sa e8b e8a h8c
  have Xac := eqX a c b ha hc hb hac hbc.symm hab had hae hcd hce hbd hbe nac ncb be ad.symm sa sc e8a e8c h8b
  have Xca := eqX c a b hc ha hb hac.symm hab hbc.symm hcd hce had hae hbd hbe nca nab be cd.symm sc sa e8c e8a h8b
  set R := extNbrs C U a with hR
  have rA : ∀ r ∈ R, G.Adj a r := fun r hr => gX hr
  have rB : ∀ r ∈ R, G.Adj b r := fun r hr => gX (Xab hr)
  have rC : ∀ r ∈ R, G.Adj c r := fun r hr => gX (Xac hr)
  have rU : ∀ r ∈ R, r ∉ U := fun r hr => uX hr
  have pick3 : ∀ r1 r2 : V, ∃ r3 ∈ R, r3 ≠ r1 ∧ r3 ≠ r2 := fun r1 r2 => by
    have h1 := Finset.pred_card_le_card_erase (s := R) (a := r1)
    have h2 := Finset.pred_card_le_card_erase (s := R.erase r1) (a := r2)
    obtain ⟨r3, hr3⟩ := Finset.card_pos.1 (by omega : 0 < ((R.erase r1).erase r2).card)
    simp only [Finset.mem_erase] at hr3
    exact ⟨r3, hr3.2.2, hr3.2.1, hr3.1⟩
  have C8a : ∀ t, t ∉ U → t ∉ R → ∀ r1 ∈ R, ∀ r2 ∈ R, r1 ≠ r2 → G.Adj t r1 → G.Adj t r2 → False := by
    intro t htU htR r1 hr1 r2 hr2 h12 ht1 ht2
    obtain ⟨r3, hr3, h31, h32⟩ := pick3 r1 r2
    have := nmU ha htU; have := nmU hb htU; have := nmU hc htU; have := nmU hd htU
    have := nmU ha (rU r1 hr1); have := nmU hb (rU r1 hr1); have := nmU hc (rU r1 hr1); have := nmU hd (rU r1 hr1)
    have := nmU ha (rU r2 hr2); have := nmU hb (rU r2 hr2); have := nmU hc (rU r2 hr2); have := nmU hd (rU r2 hr2)
    have := nmU ha (rU r3 hr3); have := nmU hb (rU r3 hr3); have := nmU hc (rU r3 hr3); have := nmU hd (rU r3 hr3)
    have t1 : t ≠ r1 := fun h => htR (h ▸ hr1)
    have t2 : t ≠ r2 := fun h => htR (h ▸ hr2)
    have t3 : t ≠ r3 := fun h => htR (h ▸ hr3)
    refine hfree (c8_list G a r1 t r2 b r3 c d ?_ (rA r1 hr1) ht1.symm ht2 (rB r2 hr2).symm (rB r3 hr3) (rC r3 hr3).symm
      cd ad.symm)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | assumption | exact Ne.symm ‹_› | exact not_false
  have C8b : ∀ r1 ∈ R, ∀ r2 ∈ R, r1 ≠ r2 → G.Adj r1 r2 → False := by
    intro r1 hr1 r2 hr2 h12 a12
    obtain ⟨r3, hr3, h31, h32⟩ := pick3 r1 r2
    have := nmU ha (rU r1 hr1); have := nmU hb (rU r1 hr1); have := nmU hc (rU r1 hr1); have := nmU hd (rU r1 hr1)
    have := nmU he (rU r1 hr1)
    have := nmU ha (rU r2 hr2); have := nmU hb (rU r2 hr2); have := nmU hc (rU r2 hr2); have := nmU hd (rU r2 hr2)
    have := nmU he (rU r2 hr2)
    have := nmU ha (rU r3 hr3); have := nmU hb (rU r3 hr3); have := nmU hc (rU r3 hr3); have := nmU hd (rU r3 hr3)
    have := nmU he (rU r3 hr3)
    refine hfree (c8_list G a r1 r2 b r3 c e d ?_ (rA r1 hr1) a12 (rB r2 hr2).symm (rB r3 hr3) (rC r3 hr3).symm
      ce de.symm ad.symm)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | assumption | exact Ne.symm ‹_› | exact not_false
  have one : ∀ t, t ∉ U → t ∉ R → (R.filter (G.Adj t)).card ≤ 1 := fun t htU htR =>
    Finset.card_le_one.2 fun r1 hr1 r2 hr2 => by
      by_contra hne
      exact C8a t htU htR r1 (Finset.mem_filter.1 hr1).1 r2 (Finset.mem_filter.1 hr2).1 hne
        (Finset.mem_filter.1 hr1).2 (Finset.mem_filter.1 hr2).2
  have hsub : C.filter (fun f => ∀ v ∈ f, v ∉ U) ⊆
      (Q.filter (· ∉ R)).biUnion (fun t => (R.filter (G.Adj t)).image (fun r => s(t, r))) := by
    intro f hf
    obtain ⟨hfC, hfU⟩ := Finset.mem_filter.1 hf
    have hfQ := hQ f hfC hfU
    induction f using Sym2.ind with
    | _ p q =>
      have hpU := hfU p (Sym2.mem_mk_left p q)
      have hqU := hfU q (Sym2.mem_mk_right p q)
      have hpQ := hfQ p (Sym2.mem_mk_left p q)
      have hqQ := hfQ q (Sym2.mem_mk_right p q)
      have hpq : G.Adj p q := G.mem_edgeSet.1 (hC.1 _ hfC)
      by_cases hpR : p ∈ R <;> by_cases hqR : q ∈ R
      · exact (C8b p hpR q hqR hpq.ne hpq).elim
      · exact Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨hqQ, hqR⟩,
          Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpR, hpq.symm⟩, Sym2.eq_swap⟩⟩
      · exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hpQ, hpR⟩,
          Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hqR, hpq⟩, rfl⟩⟩
      · exfalso
        have cov : ∀ r ∈ R, G.Adj p r ∨ G.Adj q r := by
          intro r hr
          rcases hsc.2 a r p q (mX.1 hr).2 hfC with h | h | h | h | h | h | h | h
          · exact (hpU (h ▸ ha)).elim
          · exact (hqU (h ▸ ha)).elim
          · exact (hpR (h ▸ hr)).elim
          · exact (hqR (h ▸ hr)).elim
          · rcases sa p h with h' | h' | h'
            · exact (hpU (h' ▸ hd)).elim
            · exact (hpU (h' ▸ he)).elim
            · exact (hpR h').elim
          · rcases sa q h with h' | h' | h'
            · exact (hqU (h' ▸ hd)).elim
            · exact (hqU (h' ▸ he)).elim
            · exact (hqR h').elim
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        have hcu : R ⊆ R.filter (G.Adj p) ∪ R.filter (G.Adj q) := fun r hr => by
          rcases cov r hr with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hr, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hr, h⟩)
        have := (Finset.card_le_card hcu).trans (Finset.card_union_le _ _)
        have := one p hpU hpR
        have := one q hqU hqR
        omega
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_biUnion_le (s := Q.filter (· ∉ R))
    (t := fun t => (R.filter (G.Adj t)).image (fun r => s(t, r)))
  have hc3 : ∑ t ∈ Q.filter (· ∉ R), ((R.filter (G.Adj t)).image (fun r => s(t, r))).card ≤
      ∑ t ∈ Q.filter (· ∉ R), 1 := by
    refine Finset.sum_le_sum fun t ht => Finset.card_image_le.trans ?_
    obtain ⟨htQ, htR⟩ := Finset.mem_filter.1 ht
    exact one t (hQU t htQ) htR
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hc3
  have hc4 := Finset.card_filter_le Q (· ∉ R)
  omega

/-- **Cell (5, 2) at Δ = 10** (OpenCell form). -/
theorem cell52 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (hU : U.card = 5)
    (ht : compHalfSum (edgeInducedGraph G C hC.1) U = 2)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) : C.card ≤ 49 := by
  by_contra hgt
  push Not at hgt
  have h3 := avoid_hD G hC8 C hC U 2 ht (by norm_num) hsp
  have hD2 : hD 2 = 10 := by decide
  rw [hD2] at h3
  have hA := K4D10W.acct3W C U
  have hI := K4D10W.inK_le_inducedW G C hC.1 U
  have h2E := two_le_sum G U
  have hsE := Finset.sum_le_sum (s := U) fun x _ => K4D10W.edgesAt_le G U x
  have hN : ∀ x, (extNbrs C U x).card + (U.filter (G.Adj x)).card ≤ 10 := fun x => by
    have hdis : Disjoint (extNbrs C U x) (U.filter (G.Adj x)) :=
      Finset.disjoint_left.2 fun w h1 h2 => (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h2).1
    have e := Finset.card_union_add_card_inter (extNbrs C U x) (U.filter (G.Adj x))
    rw [Finset.disjoint_iff_inter_eq_empty.1 hdis, Finset.card_empty] at e
    have hs : extNbrs C U x ∪ U.filter (G.Adj x) ⊆ G.neighborFinset x := fun w hw => by
      rcases Finset.mem_union.1 hw with h | h
      · exact (G.mem_neighborFinset x w).2 (G.mem_edgeSet.1 (hC.1 _ (Finset.mem_filter.1 h).2.2))
      · exact (G.mem_neighborFinset x w).2 (Finset.mem_filter.1 h).2
    have := Finset.card_le_card hs
    rw [G.card_neighborFinset_eq_degree] at this
    have := hdeg x
    omega
  let nf : V → ℕ := fun x => (extNbrs C U x).card
  let LU : List V := sortRel (fun x y => nf y ≤ nf x) U.toList
  have hL_perm : List.Perm LU U.toList := sortRel_perm _ _
  have hL_nd : LU.Nodup := hL_perm.nodup_iff.mpr U.nodup_toList
  have hL_len : LU.length = 5 := by rw [hL_perm.length_eq, Finset.length_toList, hU]
  have hL_mem : ∀ x, x ∈ LU ↔ x ∈ U := fun x => by rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_pair : LU.Pairwise (fun x y => nf y ≤ nf x) :=
    sortRel_pairwise (fun x y => Nat.le_total (nf y) (nf x)) (fun _ _ _ h1 h2 => Nat.le_trans h2 h1) _
  let u : Fin 5 → V := fun i => LU[i.1]'(by omega)
  have hu_mem : ∀ a, u a ∈ U := fun a => (hL_mem _).mp (List.getElem_mem _)
  have hu_inj : Function.Injective u := fun a b h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h)
  have hanti : Antitone (fun i => nf (u i)) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact List.pairwise_iff_getElem.mp hL_pair i.1 j.1 (by omega) (by omega) h
  have hUimg : Finset.univ.image u = U := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hu_mem a
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin, hU]
  have hsum : ∀ f : V → ℕ, ∑ x ∈ U, f x = ∑ i : Fin 5, f (u i) := fun f => by
    rw [← hUimg, Finset.sum_image (fun a _ b _ h => hu_inj h)]
  rw [hsum] at hA h2E hsE
  rw [hsum] at hsE
  rw [Fin.sum_univ_five] at hA h2E hsE
  rw [Fin.sum_univ_five] at hsE
  have hs : ∀ i j, bInd G u i j = bInd G u j i := fun i j => by
    unfold bInd; simp only [G.adj_comm]
  have hd : ∀ i, bInd G u i i = 1 := fun i => by unfold bInd; simp
  have hb : ∀ i j, bInd G u i j = 0 ∨ bInd G u i j = 1 := fun i j => by
    unfold bInd; split_ifs <;> simp
  have q : ∀ i j, bInd G u i j ≤ 1 := fun i j => (hb i j).elim (fun h => h ▸ Nat.zero_le 1) (fun h => h.le)
  have E0 := degU G U u hu_inj hUimg 0
  rw [Fin.sum_univ_five, hd 0] at E0
  have N0 := hN (u 0)
  have E1 := degU G U u hu_inj hUimg 1
  rw [Fin.sum_univ_five, hs 1 0, hd 1] at E1
  have N1 := hN (u 1)
  have E2 := degU G U u hu_inj hUimg 2
  rw [Fin.sum_univ_five, hs 2 0, hs 2 1, hd 2] at E2
  have N2 := hN (u 2)
  have E3 := degU G U u hu_inj hUimg 3
  rw [Fin.sum_univ_five, hs 3 0, hs 3 1, hs 3 2, hd 3] at E3
  have N3 := hN (u 3)
  have E4 := degU G U u hu_inj hUimg 4
  rw [Fin.sum_univ_five, hs 4 0, hs 4 1, hs 4 2, hs 4 3, hd 4] at E4
  have N4 := hN (u 4)
  have hu5 : ∀ i j : Fin 5, i ≠ j → u i ≠ u j := fun i j h => hu_inj.ne h
  have hA0 : ∀ {i j}, bInd G u i j = 0 → G.Adj (u i) (u j) := fun h => bInd_zero.1 h
  have hA1 : ∀ {i j}, bInd G u i j = 1 → ¬ G.Adj (u i) (u j) := fun h => bInd_one.1 h
  by_cases h8 : 8 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card
  · obtain ⟨Q, hQ5, hQU, hQ⟩ := comp52 G C hC.1 U ht (by convert (show 7 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card by omega))
    have hinQ : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ (inK C Q).card := Finset.card_le_card fun f hf =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hf).1, hQ f (Finset.mem_filter.1 hf).1 (Finset.mem_filter.1 hf).2⟩
    refine w5B_ (n := fun i => (extNbrs C U (u i)).card) ⟨w50Closes_of_graph G hC8 C hC U u hu_mem hu_inj,
      k4cl_of G hC8 C hC hdeg U u, k4pcl_of G hC8 C hC hdeg U u hu_mem,
      lq_of G hC8 C hC U u hu_mem hu_inj Q hQ5 hQU (by omega), hb, hs, (q 0 1), (q 0 2), (q 0 3), (q 0 4), (q 1 2), (q 1 3), (q 1 4), (q 2 3), (q 2 4), (q 3 4), ?_,
      (by clear * - E0 N0; beta_reduce; omega), (by clear * - E1 N1; beta_reduce; omega), (by clear * - E2 N2; beta_reduce; omega), (by clear * - E3 N3; beta_reduce; omega), (by clear * - E4 N4; beta_reduce; omega),
      (hanti (by decide : (0 : Fin 5) ≤ 1)), (hanti (by decide : (1 : Fin 5) ≤ 2)), (hanti (by decide : (2 : Fin 5) ≤ 3)), (hanti (by decide : (3 : Fin 5) ≤ 4))⟩
    beta_reduce
    clear * - hgt hA h3 hI h2E hsE E0 E1 E2 E3 E4
    omega
  · have hres : ResCl (bInd G u) (fun i => (extNbrs C U (u i)).card) := by
      intro k01 k02 k12 k03 k04 k13 k14 k23 k24 k34 c0 c1 c2 c3 c4
      beta_reduce at c0 c1 c2 c3 c4
      by_cases h7 : 7 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card
      · obtain ⟨Q, hQ5, hQU, hQ⟩ := comp52 G C hC.1 U ht (by convert h7)
        exact res_core G hC8 C hC hdeg U (u 0) (u 1) (u 2) (u 3) (u 4) (hu_mem 0) (hu_mem 1) (hu_mem 2) (hu_mem 3)
          (hu_mem 4) (hu5 0 1 (by decide)) (hu5 0 2 (by decide)) (hu5 0 3 (by decide)) (hu5 0 4 (by decide))
          (hu5 1 2 (by decide)) (hu5 1 3 (by decide)) (hu5 1 4 (by decide)) (hu5 2 3 (by decide)) (hu5 2 4 (by decide))
          (hu5 3 4 (by decide)) (hA1 k01) (hA1 k02) (hA1 k12) (hA0 k03) (hA0 k04) (hA0 k13) (hA0 k14) (hA0 k23)
          (hA0 k24) (hA0 k34) c0 c1 c2 Q hQ5 hQU hQ h7
      · clear * - hgt hA h3 hI h2E hsE E0 E1 E2 E3 E4 N0 N1 N2 N3 N4 h7 k01 k02 k12 k03 k04 k13 k14 k23 k24 k34 c0 c1 c2 c3 c4
        omega
    refine w5A_ (n := fun i => (extNbrs C U (u i)).card) ⟨w50Closes_of_graph G hC8 C hC U u hu_mem hu_inj,
      k4cl_of G hC8 C hC hdeg U u, k4pcl_of G hC8 C hC hdeg U u hu_mem, hres, hb, hs, (q 0 1), (q 0 2), (q 0 3), (q 0 4), (q 1 2), (q 1 3), (q 1 4), (q 2 3), (q 2 4), (q 3 4), ?_,
      (by clear * - E0 N0; beta_reduce; omega), (by clear * - E1 N1; beta_reduce; omega), (by clear * - E2 N2; beta_reduce; omega), (by clear * - E3 N3; beta_reduce; omega), (by clear * - E4 N4; beta_reduce; omega),
      (hanti (by decide : (0 : Fin 5) ≤ 1)), (hanti (by decide : (1 : Fin 5) ≤ 2)), (hanti (by decide : (2 : Fin 5) ≤ 3)), (hanti (by decide : (3 : Fin 5) ≤ 4))⟩
    beta_reduce
    clear * - hgt hA h3 hI h2E hsE E0 E1 E2 E3 E4 h8
    omega

end K4D10V
end

/-
  `LD3/KST.lean`: Kővári–Sós–Turán `K_{3,3}`-free double counting, tangent-line `ℕ`-inequalities,
  `hKST = (0, 3, 10, 17, 26, 36)`, superadditivity, and refutation of `|U| ∈ {0, 1, 2, 3}`
  for `Δ ≥ 10` (`PROOF_1A.md` §5). Uses `omega`/`rcases` instead of `interval_cases` (`MAJOR-1`).
-/

import LD3.CommonC6
import LD3.TutteBergeEasy
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

namespace LD3

open scoped Classical
open SimpleGraph CCKP43

/-- **Lemma 5.1 (`PROOF_1A.md`):** KST double-counting bound for `C₆`-free graphs. -/
theorem kst_choose3_bound {W : Type*} [Fintype W] (F : SimpleGraph W) (hC6 : IsC6Free F) :
    ∑ v : W, (F.degree v).choose 3 ≤ 2 * (Fintype.card W).choose 3 := by
  let s : Finset W := Finset.univ
  let t : Finset (Finset W) := Finset.powersetCard 3 Finset.univ
  let r : W → Finset W → Prop := fun v T => T ⊆ F.neighborFinset v
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := t) (r := r)
  have hL : (∑ v ∈ s, (t.bipartiteAbove r v).card) = ∑ v : W, (F.degree v).choose 3 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have heq : t.bipartiteAbove r v = Finset.powersetCard 3 (F.neighborFinset v) := by
      ext T
      simp only [Finset.mem_bipartiteAbove, t, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, r]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [heq, Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
  have hR_le : ∀ T ∈ t, (s.bipartiteBelow r T).card ≤ 2 := by
    intro T hT
    have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
    set NT := s.bipartiteBelow r T
    have hdisj : Disjoint NT T := by
      rw [Finset.disjoint_left]
      intro v hvNT hvT
      have hsub : T ⊆ F.neighborFinset v := (Finset.mem_filter.mp hvNT).2
      have hadj : F.Adj v v := (F.mem_neighborFinset v v).mp (hsub hvT)
      exact F.loopless.irrefl v hadj
    have hadj : ∀ x ∈ NT, ∀ y ∈ T, F.Adj x y := by
      intro x hx y hy
      have hsub : T ⊆ F.neighborFinset x := (Finset.mem_filter.mp hx).2
      exact (F.mem_neighborFinset x y).mp (hsub hy)
    by_contra hgt
    have h3 : 3 ≤ NT.card := by omega
    exact K33_contains_C6 hdisj h3 (by omega) hadj hC6
  have hR : (∑ T ∈ t, (s.bipartiteBelow r T).card) ≤ 2 * (Fintype.card W).choose 3 := by
    calc
      (∑ T ∈ t, (s.bipartiteBelow r T).card) ≤ ∑ _T ∈ t, 2 := Finset.sum_le_sum hR_le
      _ = t.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = 2 * (Fintype.card W).choose 3 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Nat.mul_comm]
  rw [← hL, hdc]
  exact hR

/-- **Proposition 5.2(1) (`PROOF_1A.md`):** Subtraction-free tangent-line bound (`10x ≤ C(x,3) + 40`). -/
lemma ten_mul_le_choose_three_add (x : ℕ) : 10 * x ≤ x.choose 3 + 40 := by
  induction x with
  | zero => decide
  | succ n ih =>
    rcases (by omega : n < 6 ∨ 6 ≤ n) with hlt | hge
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have hpas : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ' n 2
      have h2 : 10 ≤ n.choose 2 :=
        (by decide : 10 ≤ Nat.choose 6 2).trans (Nat.choose_le_choose 2 hge)
      omega

/-- **Proposition 5.2(2) (`PROOF_1A.md`):** Subtraction-free tangent-line bound (`15x ≤ C(x,3) + 70`). -/
lemma fifteen_mul_le_choose_three_add (x : ℕ) : 15 * x ≤ x.choose 3 + 70 := by
  induction x with
  | zero => decide
  | succ n ih =>
    rcases (by omega : n < 7 ∨ 7 ≤ n) with hlt | hge
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have hpas : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ' n 2
      have h2 : 15 ≤ n.choose 2 :=
        (by decide : 15 ≤ Nat.choose 7 2).trans (Nat.choose_le_choose 2 hge)
      omega

def hKST : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 10
  | 3 => 17
  | 4 => 26
  | _ => 36

/-- **Lemma 5.3 (`PROOF_1A.md`):** Exact KST edge bound for all `n ≤ 2 * t + 1` (`t ≤ 5`). -/
theorem c6free_card_edges_le_hKST {W : Type*} [Fintype W] (F : SimpleGraph W) (hC6 : IsC6Free F)
    {t : ℕ} (ht : t ≤ 5) (hcard : Fintype.card W ≤ 2 * t + 1) :
    F.edgeFinset.card ≤ hKST t := by
  have hk2 : F.edgeFinset.card ≤ (Fintype.card W).choose 2 :=
    SimpleGraph.card_edgeFinset_le_card_choose_two
  have hk3 := kst_choose3_bound F hC6
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges F
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · have hch : (Fintype.card W).choose 2 ≤ Nat.choose 1 2 := Nat.choose_le_choose 2 (by omega)
    have h0 : Nat.choose 1 2 = 0 := by decide
    simp only [hKST]
    omega
  · have hch : (Fintype.card W).choose 2 ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 (by omega)
    have h3 : Nat.choose 3 2 = 3 := by decide
    simp only [hKST]
    omega
  · have hch : (Fintype.card W).choose 2 ≤ Nat.choose 5 2 := Nat.choose_le_choose 2 (by omega)
    have h10 : Nat.choose 5 2 = 10 := by decide
    simp only [hKST]
    omega
  · have hsum : 20 * F.edgeFinset.card ≤ (∑ v : W, (F.degree v).choose 3) + 40 * Fintype.card W := by
      calc
        20 * F.edgeFinset.card = 10 * (2 * F.edgeFinset.card) := by omega
        _ = 10 * ∑ v : W, F.degree v := by rw [hhand]
        _ = ∑ v : W, 10 * F.degree v := Finset.mul_sum _ _ _
        _ ≤ ∑ v : W, ((F.degree v).choose 3 + 40) :=
          Finset.sum_le_sum fun v _ => ten_mul_le_choose_three_add (F.degree v)
        _ = (∑ v : W, (F.degree v).choose 3) + ∑ _v : W, 40 := Finset.sum_add_distrib
        _ = (∑ v : W, (F.degree v).choose 3) + 40 * Fintype.card W := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Nat.mul_comm]
    have hch : (Fintype.card W).choose 3 ≤ Nat.choose 7 3 := Nat.choose_le_choose 3 (by omega)
    have h35 : Nat.choose 7 3 = 35 := by decide
    simp only [hKST]
    omega
  · have hsum : 20 * F.edgeFinset.card ≤ (∑ v : W, (F.degree v).choose 3) + 40 * Fintype.card W := by
      calc
        20 * F.edgeFinset.card = 10 * (2 * F.edgeFinset.card) := by omega
        _ = 10 * ∑ v : W, F.degree v := by rw [hhand]
        _ = ∑ v : W, 10 * F.degree v := Finset.mul_sum _ _ _
        _ ≤ ∑ v : W, ((F.degree v).choose 3 + 40) :=
          Finset.sum_le_sum fun v _ => ten_mul_le_choose_three_add (F.degree v)
        _ = (∑ v : W, (F.degree v).choose 3) + ∑ _v : W, 40 := Finset.sum_add_distrib
        _ = (∑ v : W, (F.degree v).choose 3) + 40 * Fintype.card W := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Nat.mul_comm]
    have hch : (Fintype.card W).choose 3 ≤ Nat.choose 9 3 := Nat.choose_le_choose 3 (by omega)
    have h84 : Nat.choose 9 3 = 84 := by decide
    simp only [hKST]
    omega
  · have hsum : 30 * F.edgeFinset.card ≤ (∑ v : W, (F.degree v).choose 3) + 70 * Fintype.card W := by
      calc
        30 * F.edgeFinset.card = 15 * (2 * F.edgeFinset.card) := by omega
        _ = 15 * ∑ v : W, F.degree v := by rw [hhand]
        _ = ∑ v : W, 15 * F.degree v := Finset.mul_sum _ _ _
        _ ≤ ∑ v : W, ((F.degree v).choose 3 + 70) :=
          Finset.sum_le_sum fun v _ => fifteen_mul_le_choose_three_add (F.degree v)
        _ = (∑ v : W, (F.degree v).choose 3) + ∑ _v : W, 70 := Finset.sum_add_distrib
        _ = (∑ v : W, (F.degree v).choose 3) + 70 * Fintype.card W := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Nat.mul_comm]
    have hch : (Fintype.card W).choose 3 ≤ Nat.choose 11 3 := Nat.choose_le_choose 3 (by omega)
    have h165 : Nat.choose 11 3 = 165 := by decide
    simp only [hKST]
    omega

/-- **Lemma 5.4(1a) (`PROOF_1A.md`):** Superadditivity of `hKST` on `a + b ≤ 5`. -/
lemma hKST_superadditive {a b : ℕ} (hab : a + b ≤ 5) : hKST a + hKST b ≤ hKST (a + b) := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | omega | decide

/-- **Lemma 5.4(1b) (`PROOF_1A.md`):** Monotonicity of `hKST`. -/
lemma hKST_mono {a b : ℕ} (h : a ≤ b) : hKST a ≤ hKST b := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a) with
    rfl | rfl | rfl | rfl | rfl | ha5 <;>
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b) with
    rfl | rfl | rfl | rfl | rfl | hb5
  all_goals
    try omega
  all_goals
    try decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b)
    simp [hKST]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b)
    simp [hKST]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b)
    simp [hKST]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b)
    simp [hKST]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 5 ≤ b)
    simp [hKST]
  · obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le' ha5
    obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le' hb5
    simp [hKST]

private lemma sum_hKST_le_hKST_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (t : α → ℕ) (hs : ∑ x ∈ s, t x ≤ 5) :
    ∑ x ∈ s, hKST (t x) ≤ hKST (∑ x ∈ s, t x) := by
  induction s using Finset.induction with
  | empty => simp [hKST]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs ⊢
    have ih' := ih (by omega)
    have hsup := hKST_superadditive (a := t a) (b := ∑ x ∈ s, t x) hs
    have hsum_ins : ∑ x ∈ insert a s, t x = t a + ∑ x ∈ s, t x := Finset.sum_insert ha
    rw [hsum_ins]
    omega

/-- **Lemma 5.4(2) (`PROOF_1A.md`):** `|E(H - U)| ≤ hKST d` whenever `compHalfSum H U ≤ d ≤ 5`. -/
theorem delGraph_edges_le_hKST {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    (U : Finset V) {d : ℕ} (hd5 : d ≤ 5)
    (hsum : compHalfSum (edgeInducedGraph G S hS.1) U ≤ d) :
    (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card ≤ hKST d := by
  set H := edgeInducedGraph G S hS.1
  have hH_le : H ≤ G := edgeInducedGraph_le G S hS.1
  rw [card_edgeFinset_delGraph_eq_sum_components H U]
  have hcomp_le : ∀ c : (delGraph H U).ConnectedComponent,
      ((delGraph H U).induce c.supp).edgeFinset.card ≤ hKST (c.supp.ncard / 2) := by
    intro c
    have hc_le : c.supp.ncard / 2 ≤ 5 := by
      have hs : c.supp.ncard / 2 ≤ compHalfSum H U :=
        Finset.single_le_sum (fun x _ => Nat.zero_le (x.supp.ncard / 2)) (Finset.mem_univ c)
      omega
    have hc_c6 : IsC6Free ((delGraph H U).induce c.supp) := by
      let f : ((delGraph H U).induce c.supp) →g G :=
        { toFun := fun x => x.1.1
          map_rel' := fun hadj => hH_le hadj.2.2 }
      have hinj : Function.Injective f := fun x y h => Subtype.ext (Subtype.ext h)
      rintro ⟨u, p, hp, hlen⟩
      exact hC6 ⟨f u, p.map f, hp.map hinj, by simpa using hlen⟩
    have hcard_eq : Fintype.card c.supp = c.supp.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hcard_le : Fintype.card c.supp ≤ 2 * (c.supp.ncard / 2) + 1 := by omega
    convert c6free_card_edges_le_hKST ((delGraph H U).induce c.supp) hc_c6 hc_le hcard_le
  have hstep1 :
      (∑ c : (delGraph H U).ConnectedComponent, ((delGraph H U).induce c.supp).edgeFinset.card) ≤
        ∑ c : (delGraph H U).ConnectedComponent, hKST (c.supp.ncard / 2) :=
    Finset.sum_le_sum fun c _ => hcomp_le c
  have hstep2 :
      (∑ c : (delGraph H U).ConnectedComponent, hKST (c.supp.ncard / 2)) ≤
        hKST (compHalfSum H U) :=
    sum_hKST_le_hKST_sum Finset.univ (fun c : (delGraph H U).ConnectedComponent =>
      c.supp.ncard / 2) (by change compHalfSum H U ≤ 5; omega)
  exact hstep1.trans (hstep2.trans (hKST_mono hsum))

/-- **Theorem 5.5 (`PROOF_1A.md`):** Resolves all `|U| ∈ {0, 1, 2, 3}` for `Δ ≥ 10` (hence `Δ ≥ 11`). -/
theorem case_U_le_3 {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 10 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card ≤ 3)
    (hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5) :
    S.card ≤ 5 * Δ - 10 := by
  set H := edgeInducedGraph G S hS.1
  have hS_eq : S.card = H.edgeFinset.card :=
    congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
  have hsplit := card_edgeFinset_le_sum_deg_add_del H U
  have hsum_deg : ∑ x ∈ U, H.degree x ≤ U.card * Δ := by
    calc
      ∑ x ∈ U, H.degree x ≤ ∑ _x ∈ U, Δ := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact (edgeInducedGraph_degree_le G S hS.1 x).trans (hdeg x)
      _ = U.card * Δ := Finset.sum_const_nat (fun _ _ => rfl)
  have hdel := delGraph_edges_le_hKST hS hC6 U (d := 5 - U.card) (by omega) (by
    change compHalfSum H U ≤ 5 - U.card at *; omega)
  change (delGraph H U).edgeFinset.card ≤ hKST (5 - U.card) at hdel
  rcases (by omega : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3) with
    h0 | h1 | h2 | h3
  · rw [h0] at hsum_deg hdel
    have hh : hKST (5 - 0) = 36 := rfl
    simp only [zero_mul] at hsum_deg
    omega
  · rw [h1] at hsum_deg hdel
    have hh : hKST (5 - 1) = 26 := rfl
    simp only [one_mul] at hsum_deg
    omega
  · rw [h2] at hsum_deg hdel
    have hh : hKST (5 - 2) = 17 := rfl
    omega
  · rw [h3] at hsum_deg hdel
    have hh : hKST (5 - 3) = 10 := rfl
    omega

end LD3

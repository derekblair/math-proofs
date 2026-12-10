module

public import KGLow.K4_PathSplit
public import KGen.HamAvg

/-!
  #2a `K4D13.P7Free_N7`: **Lemma 3.1** (`p7free_n7_edges_le_15`: `ex(7, P_7) ≤ 15` via
  `KGen.weighted_cycle_ham_avg` on `Fin 7`).
-/

namespace K4D13

open SimpleGraph KGen KGLow

@[expose] public section

private lemma mod7_shift_inj {k₀ a b : ℕ} (ha : a < 7) (hb : b < 7)
    (heq : (k₀ + a) % 7 = (k₀ + b) % 7) : a = b := by
  have h1 : (k₀ + a) % 7 = (k₀ % 7 + a) % 7 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
  have h2 : (k₀ + b) % 7 = (k₀ % 7 + b) % 7 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  rw [h1, h2] at heq
  have hk : k₀ % 7 < 7 := Nat.mod_lt _ (by omega)
  omega

private lemma mod7_shift_ne {i₀ t : ℕ} (ht1 : 1 ≤ t) (ht6 : t ≤ 6) :
    (i₀ + t) % 7 ≠ i₀ % 7 := by
  have h1 : (i₀ + t) % 7 = (i₀ % 7 + t) % 7 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : t < 7)]
  rw [h1]
  have hk : i₀ % 7 < 7 := Nat.mod_lt _ (by omega)
  omega

private lemma succMod7_shift (k₀ t : ℕ) :
    succMod 7 (by decide) ⟨(k₀ + t) % 7, Nat.mod_lt _ (by decide)⟩ =
      ⟨(k₀ + (t + 1)) % 7, Nat.mod_lt _ (by decide)⟩ := by
  ext; dsimp [succMod]
  rw [Nat.add_mod ((k₀ + t) % 7) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- **Lemma 3.1 (`ex(7, P_7) ≤ 15`):** Every 7-vertex `P_7`-free simple graph has `≤ 15` edges. -/
theorem p7free_n7_edges_le_15 {W : Type*} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj]
    (hn : Fintype.card W = 7)
    (hnoP7 : ∀ P : List W, IsSimplePathList J P → P.length < 7) :
    J.edgeFinset.card ≤ 15 := by
  by_contra hgt
  refine Trunc.induction_on (Fintype.truncEquivFin W) fun e0 => ?_
  let e : W ≃ Fin 7 := e0.trans (Fin.castOrderIso hn).toEquiv
  let J' : SimpleGraph (Fin 7) :=
    { Adj := fun a b => J.Adj (e.symm a) (e.symm b)
      symm := ⟨fun a b h => (J.adj_comm (e.symm a) (e.symm b)).mp h⟩
      loopless := ⟨fun a h => J.loopless.irrefl (e.symm a) h⟩ }
  let _ : DecidableRel J'.Adj := fun a b => inferInstanceAs (Decidable (J.Adj (e.symm a) (e.symm b)))
  have hcard_eq : J'.edgeFinset.card = J.edgeFinset.card := by
    refine Finset.card_bij (fun x _ => Sym2.map e.symm x) ?_ ?_ ?_
    · intro x hx; rcases x with ⟨a, b⟩; exact (J.mem_edgeFinset).mpr ((J'.mem_edgeFinset).mp hx)
    · intro _ _ _ _ heq; exact Sym2.map.injective e.symm.injective heq
    · intro x hx
      rcases x with ⟨a, b⟩
      refine ⟨s(e a, e b), (J'.mem_edgeFinset).mpr ?_, ?_⟩
      · simpa [J', e.symm_apply_apply] using (J.mem_edgeFinset).mp hx
      · simp [e.symm_apply_apply]
  let w : Fin 7 → Fin 7 → ℕ := fun a b => if J'.Adj a b then 1 else 0
  have hsum_ge : 32 ≤ ∑ a : Fin 7, ∑ b ∈ Finset.univ.erase a, w a b := by
    rw [sum_erase_adj J', hcard_eq]; omega
  have havg := weighted_cycle_ham_avg (by decide : 2 ≤ 7) (by decide : 0 < 7) w
  have hfac : 6 * (Nat.factorial 7 * 5) < 6 * ∑ π : Equiv.Perm (Fin 7), hamWt (by decide) w π := by
    calc 6 * (Nat.factorial 7 * 5)
        = Nat.factorial 7 * 30 := by omega
      _ < Nat.factorial 7 * ∑ a : Fin 7, ∑ b ∈ Finset.univ.erase a, w a b :=
          Nat.mul_lt_mul_of_pos_left (by omega) (Nat.factorial_pos 7)
      _ = 6 * ∑ π : Equiv.Perm (Fin 7), hamWt (by decide) w π := havg.symm
  have htot : Fintype.card (Equiv.Perm (Fin 7)) * 5 <
      ∑ π : Equiv.Perm (Fin 7), hamWt (by decide) w π := by
    rw [Fintype.card_perm, Fintype.card_fin]; omega
  have hpi : ∃ π₀ : Equiv.Perm (Fin 7), 6 ≤ hamWt (by decide) w π₀ := by
    by_contra hnone
    have hle : ∀ π : Equiv.Perm (Fin 7), hamWt (by decide) w π ≤ 5 := fun π => by
      have : ¬ 6 ≤ hamWt (by decide) w π := fun h => hnone ⟨π, h⟩
      omega
    have hbd : ∑ π : Equiv.Perm (Fin 7), hamWt (by decide) w π ≤
        Fintype.card (Equiv.Perm (Fin 7)) * 5 := by
      calc ∑ π : Equiv.Perm (Fin 7), hamWt (by decide) w π
          ≤ ∑ _ : Equiv.Perm (Fin 7), 5 := Finset.sum_le_sum fun π _ => hle π
        _ = Fintype.card (Equiv.Perm (Fin 7)) * 5 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨π₀, hπ₀⟩ := hpi
  let Z := Finset.univ.filter (fun i : Fin 7 => w (π₀ i) (π₀ (succMod 7 (by decide) i)) = 0)
  have hZ_card : Z.card ≤ 1 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin 7 => w (π₀ i) (π₀ (succMod 7 (by decide) i)) = 0)
    have hsum_eq : hamWt (by decide) w π₀ =
        (Finset.univ.filter fun i : Fin 7 => ¬ w (π₀ i) (π₀ (succMod 7 (by decide) i)) = 0).card := by
      unfold hamWt
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [w]
      by_cases h : J'.Adj (π₀ i) (π₀ (succMod 7 (by decide) i)) <;> simp [h]
    rw [Finset.card_univ, Fintype.card_fin, ← hsum_eq] at hpart
    change Z.card + hamWt (by decide) w π₀ = 7 at hpart
    omega
  have hi0 : ∃ i₀ : Fin 7, ∀ i : Fin 7, i ≠ i₀ →
      J'.Adj (π₀ i) (π₀ (succMod 7 (by decide) i)) := by
    by_cases hZe : Z = ∅
    · refine ⟨0, fun i _ => ?_⟩
      have hnot : i ∉ Z := hZe ▸ Finset.notMem_empty i
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, w] at hnot
      by_contra hnadj; exact hnot (if_neg hnadj)
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hZe
      refine ⟨i₀, fun i hne => ?_⟩
      have hnot : i ∉ Z := fun hiZ => hne ((Finset.card_le_one.mp hZ_card) i hiZ i₀ hi₀)
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, w] at hnot
      by_contra hnadj; exact hnot (if_neg hnadj)
  obtain ⟨i₀, hi₀⟩ := hi0
  let v : ℕ → W := fun t => e.symm (π₀ ⟨(i₀.1 + 1 + t) % 7, Nat.mod_lt _ (by decide)⟩)
  have hv_inj : ∀ a b : ℕ, a < 7 → b < 7 → a ≠ b → v a ≠ v b := fun a b ha hb hne heq => by
    have h1 := congrArg Fin.val (π₀.injective (e.symm.injective heq))
    exact hne (mod7_shift_inj (k₀ := i₀.1 + 1) ha hb h1)
  have hv_adj : ∀ t : ℕ, t ≤ 5 → J.Adj (v t) (v (t + 1)) := fun t ht => by
    let k_t : Fin 7 := ⟨(i₀.1 + 1 + t) % 7, Nat.mod_lt _ (by decide)⟩
    have hne : k_t ≠ i₀ := fun h => by
      have hv := congrArg Fin.val h
      dsimp [k_t] at hv
      rw [Nat.add_assoc] at hv
      exact mod7_shift_ne (i₀ := i₀.1) (by omega) (by omega)
        (hv.trans (Nat.mod_eq_of_lt i₀.isLt).symm)
    have hadj := hi₀ k_t hne
    have hsh : succMod 7 (by decide) k_t =
        ⟨(i₀.1 + 1 + (t + 1)) % 7, Nat.mod_lt _ (by decide)⟩ := by
      dsimp [k_t]
      simpa [Nat.add_assoc] using succMod7_shift (i₀.1 + 1) t
    rw [hsh] at hadj
    exact hadj
  let P : List W := List.ofFn (fun t : Fin 7 => v t.1)
  have hP_len : P.length = 7 := by simp [P]
  have hP_nd : P.Nodup := List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
    simp only [P, List.getElem_ofFn]
    exact hv_inj i j (by simpa [hP_len] using hi) (by simpa [hP_len] using hj) (Nat.ne_of_lt hij)
  have hP_ch : P.IsChain J.Adj := List.isChain_iff_getElem.mpr fun i hi => by
    simp only [P, List.getElem_ofFn]
    exact hv_adj i (by simp [hP_len] at hi; omega)
  have hlt := hnoP7 P ⟨by omega, hP_nd, hP_ch⟩
  omega

end
end K4D13

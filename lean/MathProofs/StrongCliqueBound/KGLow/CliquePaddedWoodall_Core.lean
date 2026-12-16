import MathProofs.StrongCliqueBound.KGen.Defs
import Mathlib.Data.Fintype.Sum

/-!
  #10a `KGLow.CliquePaddedWoodall_Core`: **E4** `WoodallThm4Prop k` on `Fin n`, `hCPW`,
  **Lemma 3.2** (4-case exact superadditivity), `woodall_c2kfree_of_prop`, and
  `padCliqueGraph` + exact edge count (`PROOF_R1.md` §3).
-/

namespace KGLow

open SimpleGraph KGen

section

/-- **E4** Woodall (1972) Theorem 4 property for cycle length `2k`, stated on `Fin n` (`Type 0`). -/
def WoodallThm4Prop (k : ℕ) : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    4 * k - 3 ≤ n → KGen.IsC2kFree F k → F.edgeFinset.card ≤ n * n / 4

/-- Clique-Padded Woodall exterior edge bound `h_cpw(k, t)` (`0 ≤ t ≤ 2k - 1`). -/
def hCPW (k t : ℕ) : ℕ :=
  if t ≤ k - 1 then t * (2 * t + 1)
  else if t ≤ 2 * k - 2 then
    (4 * k * k - 6 * k + 2) - (2 * k - 2 - t) * (2 * (2 * k - 2 - t) + 1)
  else 4 * k * k - 2 * k

private def hCPWZ (k t : ℤ) : ℤ :=
  if t ≤ k - 1 then t * (2 * t + 1)
  else if t ≤ 2 * k - 2 then
    4 * (k * k) - 6 * k + 2 - (2 * k - 2 - t) * (2 * (2 * k - 2 - t) + 1)
  else 4 * (k * k) - 2 * k

private lemma hCPW_castZ {k t : ℕ} (hk : 3 ≤ k) (_ht : t ≤ 2 * k - 1) :
    (hCPW k t : ℤ) = hCPWZ k t := by
  have h6le : 6 * k ≤ 4 * k * k := Nat.mul_le_mul_right k (by omega : 6 ≤ 4 * k)
  have h2le : 2 * k ≤ 4 * k * k := Nat.mul_le_mul_right k (by omega : 2 ≤ 4 * k)
  have h4kk : ((4 * k * k : ℕ) : ℤ) = 4 * ((k : ℤ) * k) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Int.mul_assoc]
  have hk2Z : ((4 * k * k - 6 * k + 2 : ℕ) : ℤ) = 4 * ((k : ℤ) * k) - 6 * k + 2 := by
    rw [Nat.cast_add, Nat.cast_sub h6le, h4kk, Nat.cast_mul]
    simp only [Nat.cast_ofNat]
  have hk3Z : ((4 * k * k - 2 * k : ℕ) : ℤ) = 4 * ((k : ℤ) * k) - 2 * k := by
    rw [Nat.cast_sub h2le, h4kk, Nat.cast_mul, Nat.cast_ofNat]
  by_cases h1 : t ≤ k - 1
  · have h1Z : (t : ℤ) ≤ (k : ℤ) - 1 := by omega
    unfold hCPW hCPWZ
    rw [ite_eq_left h1, ite_eq_left h1Z, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  · have h1Z : ¬ ((t : ℤ) ≤ (k : ℤ) - 1) := by omega
    by_cases h2 : t ≤ 2 * k - 2
    · have h2Z : (t : ℤ) ≤ 2 * (k : ℤ) - 2 := by omega
      have hs : 2 * k - 2 - t ≤ k - 2 := by omega
      have hs_le : (2 * k - 2 - t) * (2 * (2 * k - 2 - t) + 1) ≤ 4 * k * k - 6 * k + 2 := by
        have h21 : 2 * (2 * k - 2 - t) + 1 ≤ 2 * k - 3 := by omega
        have hm1 : (2 * k - 2 - t) * (2 * (2 * k - 2 - t) + 1) ≤ (k - 2) * (2 * k - 3) :=
          Nat.mul_le_mul hs h21
        have hdiff : ((4 * k * k - 6 * k + 2 : ℕ) : ℤ) - (((k - 2) * (2 * k - 3) : ℕ) : ℤ) =
            2 * ((k : ℤ) * k) + k - 4 := by
          rw [hk2Z, Nat.cast_mul]; have hsub1 : ((k - 2 : ℕ) : ℤ) = k - 2 := by omega
          have hsub2 : ((2 * k - 3 : ℕ) : ℤ) = 2 * k - 3 := by omega
          rw [hsub1, hsub2]; grind
        have hkk : 4 ≤ 2 * (k * k) := Nat.le_trans (by decide : 4 ≤ 2 * 9)
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk hk))
        have h3 : (k - 2) * (2 * k - 3) ≤ 4 * k * k - 6 * k + 2 := by
          rw [← Int.ofNat_le]; have : (0 : ℤ) ≤ 2 * ((k : ℤ) * k) + k - 4 := by omega
          omega
        exact le_trans hm1 h3
      have hst : ((2 * k - 2 - t : ℕ) : ℤ) = 2 * (k : ℤ) - 2 - t := by omega
      unfold hCPW hCPWZ
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1Z, ite_eq_left h2Z]
      simp only [Nat.cast_sub hs_le, hk2Z, Nat.cast_mul, hst, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    · have h2Z : ¬ ((t : ℤ) ≤ 2 * (k : ℤ) - 2) := by omega
      unfold hCPW hCPWZ
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1Z, ite_eq_right h2Z]
      exact hk3Z

/-- **Lemma 3.2 (Exact Superadditivity of `hCPW`):** for `3 ≤ k` and `a + b ≤ 2k - 1`,
`hCPW k a + hCPW k b ≤ hCPW k (a + b)`. -/
theorem hCPW_superadd {k a b : ℕ} (hk : 3 ≤ k) (hab : a + b ≤ 2 * k - 1) :
    hCPW k a + hCPW k b ≤ hCPW k (a + b) := by
  have auxZ : ∀ {k a b : ℤ}, 3 ≤ k → 0 ≤ a → 0 ≤ b → b ≤ k - 1 → a + b ≤ 2 * k - 1 →
      hCPWZ k a + hCPWZ k b ≤ hCPWZ k (a + b) := by
    intro k a b hk ha hb hbk habZ
    have hbb : hCPWZ k b = b * (2 * b + 1) := by unfold hCPWZ; rw [ite_eq_left hbk]
    rw [hbb]
    by_cases h1 : a + b ≤ k - 1
    · have ha1 : a ≤ k - 1 := by omega
      have ha_eq : hCPWZ k a = a * (2 * a + 1) := by unfold hCPWZ; rw [ite_eq_left ha1]
      have hab_eq : hCPWZ k (a + b) = (a + b) * (2 * (a + b) + 1) := by unfold hCPWZ; rw [ite_eq_left h1]
      rw [ha_eq, hab_eq]
      have hid : (a + b) * (2 * (a + b) + 1) - a * (2 * a + 1) - b * (2 * b + 1) = 4 * (a * b) := by grind
      have hnn := Int.mul_nonneg ha hb
      omega
    · by_cases htop : a + b = 2 * k - 1
      · by_cases hb0 : b = 0
        · rw [hb0]; simp [hCPWZ]
        · have ha_lo : ¬ a ≤ k - 1 := by omega
          have ha_hi : a ≤ 2 * k - 2 := by omega
          have ha_eq : hCPWZ k a = 4 * (k * k) - 6 * k + 2 -
              (2 * k - 2 - a) * (2 * (2 * k - 2 - a) + 1) := by
            unfold hCPWZ; rw [ite_eq_right ha_lo, ite_eq_left ha_hi]
          have hab_eq : hCPWZ k (a + b) = 4 * (k * k) - 2 * k := by
            unfold hCPWZ; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [ha_eq, hab_eq]
          have hid : (4 * (k * k) - 2 * k) - (4 * (k * k) - 6 * k + 2 -
              (2 * k - 2 - a) * (2 * (2 * k - 2 - a) + 1)) - b * (2 * b + 1) =
              4 * (k - 1 - b) + 3 := by grind
          omega
      · have hab2 : a + b ≤ 2 * k - 2 := by omega
        have hab_eq : hCPWZ k (a + b) = 4 * (k * k) - 6 * k + 2 -
            (2 * k - 2 - (a + b)) * (2 * (2 * k - 2 - (a + b)) + 1) := by
          unfold hCPWZ; rw [ite_eq_right h1, ite_eq_left hab2]
        by_cases ha1 : a ≤ k - 1
        · have ha_eq : hCPWZ k a = a * (2 * a + 1) := by unfold hCPWZ; rw [ite_eq_left ha1]
          rw [ha_eq, hab_eq]
          let x := k - 1 - a
          let y := k - 1 - b
          have hid : 4 * (k * k) - 6 * k + 2 -
              (2 * k - 2 - (a + b)) * (2 * (2 * k - 2 - (a + b)) + 1) -
              a * (2 * a + 1) - b * (2 * b + 1) =
              4 * ((x + y) * (k - 1 - x - y)) + 4 * (x * y) := by dsimp [x, y]; grind
          have hp1 : 0 ≤ (x + y) * (k - 1 - x - y) := Int.mul_nonneg (by omega) (by omega)
          have hp2 : 0 ≤ x * y := Int.mul_nonneg (by omega) (by omega)
          omega
        · have ha_hi : a ≤ 2 * k - 2 := by omega
          have ha_eq : hCPWZ k a = 4 * (k * k) - 6 * k + 2 -
              (2 * k - 2 - a) * (2 * (2 * k - 2 - a) + 1) := by
            unfold hCPWZ; rw [ite_eq_right ha1, ite_eq_left ha_hi]
          rw [ha_eq, hab_eq]
          have hid : (4 * (k * k) - 6 * k + 2 -
              (2 * k - 2 - (a + b)) * (2 * (2 * k - 2 - (a + b)) + 1)) -
              (4 * (k * k) - 6 * k + 2 -
              (2 * k - 2 - a) * (2 * (2 * k - 2 - a) + 1)) - b * (2 * b + 1) =
              4 * (b * (2 * k - 2 - a - b)) := by grind
          have hp : 0 ≤ b * (2 * k - 2 - a - b) := Int.mul_nonneg hb (by omega)
          omega
  rw [← Int.ofNat_le, Nat.cast_add, hCPW_castZ hk (by omega), hCPW_castZ hk (by omega),
    hCPW_castZ hk hab]
  by_cases hb1 : b ≤ k - 1
  · exact auxZ (by omega) (Int.natCast_nonneg a) (Int.natCast_nonneg b) (by omega) (by omega)
  · have ha1 : a ≤ k - 1 := by omega
    rw [add_comm (hCPWZ k a) (hCPWZ k b), Nat.add_comm a b]
    exact auxZ (by omega) (Int.natCast_nonneg b) (Int.natCast_nonneg a) (by omega) (by omega)

/-- Transport `WoodallThm4Prop k` (`Fin n`) to any finite `Type*` via `Fintype.equivFin`. -/
lemma woodall_c2kfree_of_prop {k : ℕ} (hW : WoodallThm4Prop k)
    {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hn : 4 * k - 3 ≤ Fintype.card W) (hC2k : KGen.IsC2kFree F k) :
    F.edgeFinset.card ≤ Fintype.card W * Fintype.card W / 4 := by
  let e := Fintype.equivFin W
  let F' : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun a b => F.Adj (e.symm a) (e.symm b)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => F.loopless.irrefl _ h⟩ }
  let _ : DecidableRel F'.Adj := fun a b => inferInstanceAs (Decidable (F.Adj (e.symm a) (e.symm b)))
  let emb : F' ↪g F := ⟨e.symm.toEmbedding, Iff.rfl⟩
  have hC2k' : KGen.IsC2kFree F' k := KGen.isC2kFree_of_embedding emb hC2k
  have hcard : F.edgeFinset.card = F'.edgeFinset.card := by
    refine Finset.card_bij (fun p _ => Sym2.map e p) ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨x, y⟩
      have hadj : F.Adj x y := (F.mem_edgeFinset).mp hp
      rw [Sym2.map_mk, F'.mem_edgeFinset]
      change F.Adj (e.symm (e x)) (e.symm (e y))
      simpa [e.symm_apply_apply] using hadj
    · intro _ _ _ _ heq; exact Sym2.map.injective e.injective heq
    · intro p' hp'
      rcases p' with ⟨a, b⟩
      have hadj : F.Adj (e.symm a) (e.symm b) := (F'.mem_edgeFinset).mp hp'
      exact ⟨s(e.symm a, e.symm b), (F.mem_edgeFinset).mpr hadj, by simp [e.apply_symm_apply]⟩
  rw [hcard]
  exact hW (Fintype.card W) F' hn hC2k'

/-- 1-vertex clique gluing `K^+ = K ⊔_{v₀} K_{r+1}` on `W ⊕ Fin r`. -/
def padCliqueGraph {W : Type*} (K : SimpleGraph W) (v₀ : W) (r : ℕ) :
    SimpleGraph (W ⊕ Fin r) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => K.Adj x y
    | Sum.inl x, Sum.inr _ => x = v₀
    | Sum.inr _, Sum.inl y => y = v₀
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun a b h => by
    cases a <;> cases b <;> dsimp at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact Ne.symm h⟩
  loopless := ⟨fun a h => by
    cases a <;> dsimp at h
    · exact K.loopless.irrefl _ h
    · exact absurd rfl h⟩

lemma padCliqueGraph_card_edges {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (v₀ : W) (r : ℕ)
    [DecidableRel (padCliqueGraph K v₀ r).Adj] :
    (padCliqueGraph K v₀ r).edgeFinset.card = K.edgeFinset.card + (r + 1) * r / 2 := by
  let Kp := padCliqueGraph K v₀ r
  have hdeg_inl : ∀ x : W, Kp.degree (Sum.inl x) = K.degree x + (if x = v₀ then r else 0) := by
    intro x
    rw [← Kp.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree]
    by_cases hxv : x = v₀
    · rw [ite_eq_left hxv]
      have heq : Kp.neighborFinset (Sum.inl x) =
          (K.neighborFinset x).map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
        ext z
        rw [Kp.mem_neighborFinset]
        cases z with
        | inl y => simp [Kp, padCliqueGraph, K.mem_neighborFinset]
        | inr j => simp [Kp, padCliqueGraph, hxv]
      have hdisj : Disjoint ((K.neighborFinset x).map Function.Embedding.inl)
          (Finset.univ.map Function.Embedding.inr : Finset (W ⊕ Fin r)) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hz1
        obtain ⟨_, _, h⟩ := Finset.mem_map.mp hz2
        cases h
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
    · rw [ite_eq_right hxv]
      have heq : Kp.neighborFinset (Sum.inl x) = (K.neighborFinset x).map Function.Embedding.inl := by
        ext z
        rw [Kp.mem_neighborFinset]
        cases z with
        | inl y => simp [Kp, padCliqueGraph, K.mem_neighborFinset]
        | inr j => simp [Kp, padCliqueGraph, hxv]
      rw [heq, Finset.card_map]; rfl
  have hdeg_inr : ∀ i : Fin r, Kp.degree (Sum.inr i) = r := fun i => by
    have hrpos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt
    rw [← Kp.card_neighborFinset_eq_degree]
    have heq : Kp.neighborFinset (Sum.inr i) =
        insert (Sum.inl v₀) ((Finset.univ.erase i).map Function.Embedding.inr) := by
      ext z
      rw [Kp.mem_neighborFinset]
      cases z with
      | inl y => simp [Kp, padCliqueGraph, eq_comm]
      | inr j => simp [Kp, padCliqueGraph, ne_comm]
    have hnot : (Sum.inl v₀ : W ⊕ Fin r) ∉ (Finset.univ.erase i).map Function.Embedding.inr := by
      intro h; obtain ⟨_, _, h1⟩ := Finset.mem_map.mp h; cases h1
    rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hsum := Kp.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp_rw [hdeg_inl, hdeg_inr, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ] at hsum
  simp only [ite_eq_left trivial] at hsum
  rw [K.sum_degrees_eq_twice_card_edges] at hsum
  have hinr_sum : ∑ _i : Fin r, r = r * r := by simp
  rw [hinr_sum] at hsum
  have heven : 2 * ((r + 1) * r / 2) = (r + 1) * r := by
    rcases Nat.even_or_odd r with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [hq, show (q + q + 1) * (q + q) = 2 * ((q + q + 1) * q) by
        rw [Nat.mul_comm (q + q + 1) _, show q + q = 2 * q by omega, Nat.mul_assoc 2 q _,
          Nat.mul_comm q (2 * q + 1)],
        Nat.mul_div_right _ (by decide)]
    · rw [hq, show (2 * q + 1 + 1) * (2 * q + 1) = 2 * ((q + 1) * (2 * q + 1)) by
        rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, Nat.mul_assoc 2 _ _],
        Nat.mul_div_right _ (by decide)]
  have hmul : (r + 1) * r = r + r * r := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  dsimp only [Kp] at hsum
  omega

end
end KGLow

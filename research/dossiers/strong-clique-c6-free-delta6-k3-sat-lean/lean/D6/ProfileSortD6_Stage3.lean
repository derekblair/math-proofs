module

public import D6.ProfileSortD6_Stage1

/-!
# D6.ProfileSortD6_Stage3

`ProfileSortedWitness` (extending `SortedWitness` with exact anchor profile
`(k11, k10, k01)`) and invariant-preserving `sort_stage3_inv` (`SB2` on `O`
fixing `{0, 1} ∪ S`).
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

structure ProfileSortedWitness (Δ T : ℕ) extends SortedWitness Δ T where
  k11 : ℕ
  k10 : ℕ
  k01 : ℕ
  hk_sum : k11 + k10 + k01 = r₀ - 2
  hk_deg0 : k11 + k10 ≤ Δ - 1
  hk_deg1 : k11 + k01 ≤ Δ - 1
  hk11_adj : ∀ i : ℕ, ∀ hi : i < k11,
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩ ∧
    G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩
  hk10_adj : ∀ i : ℕ, ∀ hi : i < k10,
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩ ∧
    ¬ G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩
  hk01_adj : ∀ i : ℕ, ∀ hi : i < k01,
    ¬ G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + k10 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩ ∧
    G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + k10 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩

theorem ProfileSortedWitness.deg0_eq {Δ T : ℕ} (w : ProfileSortedWitness Δ T) :
    w.G'.degree ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ = 1 + w.k11 + w.k10 :=
  (profile_deg_k11_eq w.toReducedWitness w.k11 w.k10 w.k01 w.hk_sum
    w.hk11_adj w.hk10_adj w.hk01_adj).1

theorem ProfileSortedWitness.deg1_eq {Δ T : ℕ} (w : ProfileSortedWitness Δ T) :
    w.G'.degree ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ = 1 + w.k11 + w.k01 :=
  (profile_deg_k11_eq w.toReducedWitness w.k11 w.k10 w.k01 w.hk_sum
    w.hk11_adj w.hk10_adj w.hk01_adj).2.1

theorem ProfileSortedWitness.k11_eq_k11_count {Δ T : ℕ} (w : ProfileSortedWitness Δ T) :
    w.k11 = k11_count w.toReducedWitness :=
  (profile_deg_k11_eq w.toReducedWitness w.k11 w.k10 w.k01 w.hk_sum
    w.hk11_adj w.hk10_adj w.hk01_adj).2.2

private lemma liftBlockPerm_reflS_lt_r0 {n' r₀ : ℕ} (hr₀_ge : 2 ≤ r₀) (hr₀_le : r₀ ≤ n')
    (σO : Equiv.Perm (Fin (n' - r₀))) {v : Fin n'} (hv : v.1 < r₀) :
    liftBlockPerm hr₀_ge hr₀_le (Equiv.refl _) σO v = v := by
  by_cases h2 : v.1 < 2
  · exact liftBlockPerm_lt2 h2
  · dsimp only [liftBlockPerm, Equiv.coe_fn_mk]
    rw [dif_neg h2, dif_pos hv]
    apply Fin.ext
    dsimp only
    rw [Equiv.refl_apply]
    dsimp only
    omega

theorem sort_stage3_inv {Δ T : ℕ} (w₁ : ProfileStage1Witness Δ T)
    (P : ∀ {W : Type}, SimpleGraph W → Prop)
    (hP : ∀ e : Equiv.Perm (Fin w₁.n'), P w₁.G' → P (w₁.G'.comap e))
    (hw₁P : P w₁.G') :
    ∃ sw : ProfileSortedWitness Δ T,
      sw.n' = w₁.n' ∧ sw.r₀ = w₁.r₀ ∧
      sw.k11 = w₁.k11 ∧ sw.k10 = w₁.k10 ∧ sw.k01 = w₁.k01 ∧
      P sw.G' := by
  have h0_lt : 0 < w₁.n' := by have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega
  have h1_lt : 1 < w₁.n' := by have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega
  let wBase := w₁.toReducedWitness
  let keyO : Fin (wBase.n' - wBase.r₀) → { l : List Bool // l.length = wBase.r₀ - 2 } :=
    fun o => ⟨rowO wBase o.1, rowO_length wBase o.1⟩
  let geO : { l : List Bool // l.length = wBase.r₀ - 2 } →
      { l : List Bool // l.length = wBase.r₀ - 2 } → Prop :=
    fun a b => lexGeListBool a.1 b.1 = true
  have hgeO_tot : ∀ a b, geO b a ∨ geO a b := fun a b => lexGeListBool_total b.1 a.1
  have hgeO_trans : ∀ a b c, geO b a → geO c b → geO c a := fun a b c hab hbc =>
    lexGeListBool_trans c.1 b.1 a.1 c.2 b.2 a.2 hbc hab
  obtain ⟨πO, hπO⟩ := exists_perm_antitone (fun a b => geO b a) hgeO_tot hgeO_trans keyO
  let eO : Equiv.Perm (Fin w₁.n') := liftBlockPerm w₁.hr₀_ge w₁.hr₀_le_n' (Equiv.refl _) πO
  have heO_lt : ∀ v : Fin w₁.n', v.1 < w₁.r₀ → eO v = v := fun v hv =>
    liftBlockPerm_reflS_lt_r0 w₁.hr₀_ge w₁.hr₀_le_n' πO hv
  have heO0 : eO ⟨0, h0_lt⟩ = ⟨0, h0_lt⟩ := heO_lt _ (by dsimp; have := w₁.hr₀_ge; omega)
  have heO1 : eO ⟨1, h1_lt⟩ = ⟨1, h1_lt⟩ := heO_lt _ (by dsimp; have := w₁.hr₀_ge; omega)
  have heOR : ∀ v : Fin w₁.n', (eO v).1 < w₁.r₀ ↔ v.1 < w₁.r₀ :=
    liftBlockPerm_lt_r0_iff w₁.hr₀_ge w₁.hr₀_le_n' (Equiv.refl _) πO
  let w_tr : ReducedWitness Δ T := transportWitness wBase eO heO0 heO1 heOR
  have hw_n : w_tr.n' = w₁.n' := rfl
  have hw_r : w_tr.r₀ = w₁.r₀ := rfl
  have hrB : wBase.r₀ = w₁.r₀ := rfl
  have hnB : wBase.n' = w₁.n' := rfl
  have hsorted_O : ∀ o : ℕ, o + 1 < w_tr.n' - w_tr.r₀ →
      lexGeListBool (rowO w_tr o) (rowO w_tr (o + 1)) = true := by
    intro o ho
    have ho_1 : o + 1 < wBase.n' - wBase.r₀ := ho
    have ho_0 : o < wBase.n' - wBase.r₀ := by omega
    have hle : (⟨o, ho_0⟩ : Fin (wBase.n' - wBase.r₀)) ≤ ⟨o + 1, ho_1⟩ :=
      Fin.le_def.mpr (by dsimp only; omega)
    have hge : geO (keyO (πO ⟨o, ho_0⟩)) (keyO (πO ⟨o + 1, ho_1⟩)) :=
      hπO ⟨o, ho_0⟩ ⟨o + 1, ho_1⟩ hle
    have hrow_eq : ∀ q (hq : q < w_tr.n' - w_tr.r₀),
        rowO w_tr q = rowO wBase (πO ⟨q, hq⟩).1 := by
      intro q hq
      unfold rowO
      change List.map _ (List.range (wBase.r₀ - 2)) = List.map _ (List.range (wBase.r₀ - 2))
      apply List.map_congr_left
      intro s hs
      have hslt : s < wBase.r₀ - 2 := List.mem_range.mp hs
      have h2s : 2 + s < w_tr.n' := by have := w_tr.hr₀_le_n'; omega
      have hrq : w_tr.r₀ + q < w_tr.n' := by have := w_tr.hr₀_le_n'; omega
      have hqo : (πO ⟨q, hq⟩).1 < wBase.n' - wBase.r₀ := (πO ⟨q, hq⟩).isLt
      have hrqo : wBase.r₀ + (πO ⟨q, hq⟩).1 < wBase.n' := by have := wBase.hr₀_le_n'; omega
      have hfix : eO ⟨2 + s, h2s⟩ = ⟨2 + s, h2s⟩ := heO_lt _ (by rw [← hrB]; dsimp; omega)
      have heqo : eO ⟨w_tr.r₀ + q, hrq⟩ = ⟨wBase.r₀ + (πO ⟨q, hq⟩).1, hrqo⟩ :=
        Fin.ext (by
          have h := liftBlockPerm_O (hr₀_ge := w₁.hr₀_ge) (hr₀_le := w₁.hr₀_le_n')
            (σS := Equiv.refl _) (σO := πO) (o := q) (by rw [← hw_n, ← hw_r]; exact hq)
          have hv := congrArg Fin.val h
          dsimp only at hv ⊢
          exact hv)
      have hadj : w_tr.G'.Adj ⟨2 + s, h2s⟩ ⟨w_tr.r₀ + q, hrq⟩ ↔
          wBase.G'.Adj ⟨2 + s, h2s⟩ ⟨wBase.r₀ + (πO ⟨q, hq⟩).1, hrqo⟩ := by
        dsimp only [w_tr, transportWitness]
        rw [SimpleGraph.comap_adj]
        exact iff_of_eq (congrArg₂ wBase.G'.Adj hfix heqo)
      rw [dif_pos ⟨h2s, hrq⟩, dif_pos ⟨h2s, hrqo⟩]
      simp only [hadj]
    rw [hrow_eq o (by omega), hrow_eq (o + 1) ho]
    exact hge
  have hsorted_S : ∀ s : ℕ, ∀ hs : s + 1 < w_tr.r₀ - 2,
      (w_tr.G'.Adj ⟨0, by have := w_tr.hr₀_ge; have := w_tr.hr₀_le_n'; omega⟩
              ⟨2 + (s + 1), by have := w_tr.hr₀_le_n'; omega⟩ →
       w_tr.G'.Adj ⟨0, by have := w_tr.hr₀_ge; have := w_tr.hr₀_le_n'; omega⟩
              ⟨2 + s, by have := w_tr.hr₀_le_n'; omega⟩) ∧
      (w_tr.G'.Adj ⟨0, by have := w_tr.hr₀_ge; have := w_tr.hr₀_le_n'; omega⟩
              ⟨2 + s, by have := w_tr.hr₀_le_n'; omega⟩ →
       w_tr.G'.Adj ⟨0, by have := w_tr.hr₀_ge; have := w_tr.hr₀_le_n'; omega⟩
              ⟨2 + (s + 1), by have := w_tr.hr₀_le_n'; omega⟩ →
       w_tr.G'.Adj ⟨1, by have := w_tr.hr₀_ge; have := w_tr.hr₀_le_n'; omega⟩
              ⟨2 + (s + 1), by have := w_tr.hr₀_le_n'; omega⟩ →
       w_tr.G'.Adj ⟨1, by have := w_tr.hr₀_ge; have := w_tr.hr₀_le_n'; omega⟩
              ⟨2 + s, by have := w_tr.hr₀_le_n'; omega⟩) := by
    intro s hs
    have h2s : 2 + s < w₁.n' := by have := w₁.hr₀_le_n'; omega
    have h2s1 : 2 + (s + 1) < w₁.n' := by have := w₁.hr₀_le_n'; omega
    have hsfix : eO ⟨2 + s, h2s⟩ = ⟨2 + s, h2s⟩ := heO_lt _ (by dsimp; omega)
    have hs1fix : eO ⟨2 + (s + 1), h2s1⟩ = ⟨2 + (s + 1), h2s1⟩ := heO_lt _ (by dsimp; omega)
    have hprev := w₁.hsorted_S s (by change s + 1 < w_tr.r₀ - 2; exact hs)
    constructor
    · intro ha
      change w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨2 + (s + 1), h2s1⟩) at ha
      rw [heO0, hs1fix] at ha
      change w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨2 + s, h2s⟩)
      rw [heO0, hsfix]
      exact hprev.1 ha
    · intro ha hb hc
      change w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨2 + s, h2s⟩) at ha
      change w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨2 + (s + 1), h2s1⟩) at hb
      change w₁.G'.Adj (eO ⟨1, h1_lt⟩) (eO ⟨2 + (s + 1), h2s1⟩) at hc
      rw [heO0, hsfix] at ha
      rw [heO0, hs1fix] at hb
      rw [heO1, hs1fix] at hc
      change w₁.G'.Adj (eO ⟨1, h1_lt⟩) (eO ⟨2 + s, h2s⟩)
      rw [heO1, hsfix]
      exact hprev.2 ha hb hc
  refine ⟨{
    toSortedWitness := {
      toReducedWitness := w_tr
      hsorted_S := hsorted_S
      hsorted_O := hsorted_O
    }
    k11 := w₁.k11
    k10 := w₁.k10
    k01 := w₁.k01
    hk_sum := w₁.hk_sum
    hk_deg0 := w₁.hk_deg0
    hk_deg1 := w₁.hk_deg1
    hk11_adj := fun i hi => by
      have hlt : 2 + i < w₁.n' := by have := w₁.hk_sum; have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega
      have hfix := heO_lt ⟨2 + i, hlt⟩ (by dsimp; have := w₁.hk_sum; omega)
      change w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨2 + i, hlt⟩) ∧ w₁.G'.Adj (eO ⟨1, h1_lt⟩) (eO ⟨2 + i, hlt⟩)
      rw [heO0, heO1, hfix]; exact w₁.hk11_adj i hi
    hk10_adj := fun i hi => by
      have hlt : 2 + w₁.k11 + i < w₁.n' := by
        have := w₁.hk_sum; have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega
      have hfix := heO_lt ⟨2 + w₁.k11 + i, hlt⟩ (by dsimp; have := w₁.hk_sum; omega)
      change w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨2 + w₁.k11 + i, hlt⟩) ∧
        ¬ w₁.G'.Adj (eO ⟨1, h1_lt⟩) (eO ⟨2 + w₁.k11 + i, hlt⟩)
      rw [heO0, heO1, hfix]; exact w₁.hk10_adj i hi
    hk01_adj := fun i hi => by
      have hlt : 2 + w₁.k11 + w₁.k10 + i < w₁.n' := by
        have := w₁.hk_sum; have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega
      have hfix := heO_lt ⟨2 + w₁.k11 + w₁.k10 + i, hlt⟩ (by dsimp; have := w₁.hk_sum; omega)
      change ¬ w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨2 + w₁.k11 + w₁.k10 + i, hlt⟩) ∧
        w₁.G'.Adj (eO ⟨1, h1_lt⟩) (eO ⟨2 + w₁.k11 + w₁.k10 + i, hlt⟩)
      rw [heO0, heO1, hfix]; exact w₁.hk01_adj i hi
  }, rfl, rfl, rfl, rfl, rfl, hP eO hw₁P⟩

end

end D6

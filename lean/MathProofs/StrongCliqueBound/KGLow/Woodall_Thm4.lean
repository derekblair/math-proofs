import MathProofs.StrongCliqueBound.KGLow.Woodall_WeakPancyclic
import MathProofs.StrongCliqueBound.KGLow.Woodall_Dirac

/-!
  #5b `KGLow.Woodall_Thm4`: **Theorem W6 (`erdos_gallai_cycle_edges_le`, 1959)**,
  **Theorem W7 (`woodall_thm4_cycles`, Woodall 1972 Theorem 4)**, and
  **Corollary W0 (`woodall_thm4_c2kfree`)** (`PROOF_R1.md` §2.6).
-/

namespace KGLow

open SimpleGraph

section

private lemma card_subtype_ne {W : Type*} [Fintype W] [DecidableEq W] (w : W) :
    Fintype.card {x : W | x ≠ w} = Fintype.card W - 1 := by
  classical
  rw [Fintype.card_subtype]
  have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (p := fun x => x = w)
  have h1 : (Finset.univ.filter fun x => x = w) = {w} := by ext x; simp
  have h2 : (Finset.univ.filter fun x : W => x ∈ {y | y ≠ w}) = (Finset.univ.filter fun x => ¬ x = w) := by
    ext x; simp [ne_eq]
  simp only [h1, Finset.card_singleton, Finset.card_univ] at hp
  rw [h2]; omega

private lemma erdos_gallai_aux (d : ℕ) (hd : 3 ≤ d) :
    ∀ n, 1 ≤ n → ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (F : SimpleGraph W) [DecidableRel F.Adj],
      Fintype.card W = n →
      (¬ ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ d ≤ p.length) →
      2 * F.edgeFinset.card ≤ (d - 1) * (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 W _ _ F _ hn hno
    classical
    by_cases hbase : n ≤ d - 1
    · have h1 := F.card_edgeFinset_le_card_choose_two
      rw [hn, Nat.choose_two_right] at h1
      have h2 : 2 * F.edgeFinset.card ≤ 2 * (n * (n - 1) / 2) := Nat.mul_le_mul_left 2 h1
      have h3 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
      have h4 : n * (n - 1) ≤ (d - 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) hbase
      exact h2.trans (h3.trans h4)
    · have hnd : d ≤ n := by omega
      by_cases hconn : F.Preconnected
      · by_cases hcut : ∀ w : W, (F.induce {x : W | x ≠ w}).Preconnected
        · by_cases hlow : ∃ w : W, 2 * F.degree w ≤ d - 1
          · rcases hlow with ⟨w, hw_deg⟩
            let S : Set W := {x : W | x ≠ w}
            let F' := F.induce S
            have hn' : Fintype.card S = n - 1 := by rw [← hn]; exact card_subtype_ne w
            have hno' : ¬ ∃ (u : S) (p : F'.Walk u u), p.IsCycle ∧ d ≤ p.length := by
              rintro ⟨u, p, hp, hplen⟩
              obtain ⟨u', q, hq, hqlen⟩ := isCycle_induce_of_subset hp
              exact hno ⟨u', q, hq, hqlen ▸ hplen⟩
            have hIH := ih (n - 1) (by omega) (by omega) F' hn' hno'
            have hsub2 : n - 1 - 1 = n - 2 := by omega
            rw [hsub2] at hIH
            have he_split := card_edgeFinset_induce_ne F w
            have hstep : (d - 1) * (n - 2) + (d - 1) = (d - 1) * (n - 1) := by
              have : (n - 2) + 1 = n - 1 := by omega
              rw [← this, Nat.mul_add, Nat.mul_one]
            have hdeg_le : 2 * F.edgeFinset.card ≤ (d - 1) * (n - 2) + (d - 1) := by
              have : F'.edgeFinset.card = (F.induce {x : W | x ≠ w}).edgeFinset.card := rfl
              omega
            exact hdeg_le.trans_eq hstep
          · push Not at hlow
            have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
            have h2 : IsTwoConnected F := ⟨by omega, ⟨hconn⟩, hcut⟩
            let s := (d + 1) / 2
            have hs2 : 2 ≤ s := by omega
            have hdeg : ∀ w : W, s ≤ F.degree w := fun w => by have := hlow w; omega
            obtain ⟨u, p, hp, hplen⟩ := dirac_two_connected_cycle F h2 hs2 hdeg
            have hle : d ≤ p.length := by
              have hmin : d ≤ min (Fintype.card W) (2 * s) := le_min (by omega) (by omega)
              exact hmin.trans hplen
            exact absurd ⟨u, p, hp, hle⟩ hno
        · push Not at hcut
          rcases hcut with ⟨w, hnotc⟩
          let V' := {x : W | x ≠ w}
          let G' := F.induce V'
          have hne_reach : ∃ u' v' : V', ¬ G'.Reachable u' v' := by
            by_contra h; push Not at h; exact hnotc h
          rcases hne_reach with ⟨u', v', huv'⟩
          let S₁ : Finset W := Finset.univ.filter fun x => x = w ∨ ∃ h : x ≠ w, G'.Reachable u' ⟨x, h⟩
          let S₂ : Finset W := Finset.univ.filter fun x => x = w ∨ ∃ h : x ≠ w, ¬ G'.Reachable u' ⟨x, h⟩
          have hunion : S₁ ∪ S₂ = Finset.univ := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂]
            by_cases hxw : x = w
            · simp [hxw]
            · simp [hxw, Classical.em]
          have hinter : S₁ ∩ S₂ = {w} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, S₁, S₂]
            constructor
            · rintro ⟨hxw | ⟨_, hr⟩, hxw2 | ⟨_, hnr⟩⟩
              · exact hxw
              · exact hxw
              · exact hxw2
              · exact absurd hr hnr
            · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
          have hcard12 : S₁.card + S₂.card = n + 1 := by
            have hc := Finset.card_union_add_card_inter S₁ S₂
            rw [hunion, hinter, Finset.card_univ, hn, Finset.card_singleton] at hc
            exact hc.symm
          have hu1 : u'.1 ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u'.2, Reachable.refl _⟩⟩
          have hv2 : v'.1 ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨v'.2, huv'⟩⟩
          have hv1 : v'.1 ∉ S₁ := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁]
            rintro (heq | ⟨_, hr⟩)
            · exact v'.2 heq
            · exact huv' hr
          have hu2 : u'.1 ∉ S₂ := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂]
            rintro (heq | ⟨_, hnr⟩)
            · exact u'.2 heq
            · exact hnr (Reachable.refl _)
          have hw1 : w ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
          have hw2 : w ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
          have hS₁_ge2 : 2 ≤ S₁.card := Finset.one_lt_card.mpr ⟨w, hw1, u'.1, hu1, u'.2.symm⟩
          have hS₂_ge2 : 2 ≤ S₂.card := Finset.one_lt_card.mpr ⟨w, hw2, v'.1, hv2, v'.2.symm⟩
          have hS₁_lt : S₁.card < n := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ S₁, fun h => hv1 (h ▸ Finset.mem_univ _)⟩)
            rw [Finset.card_univ, hn] at this; exact this
          have hS₂_lt : S₂.card < n := by
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ S₂, fun h => hu2 (h ▸ Finset.mem_univ _)⟩)
            rw [Finset.card_univ, hn] at this; exact this
          have hsplit : ∀ e ∈ F.edgeFinset, (e.toFinset ⊆ S₁ ∧ ¬ e.toFinset ⊆ S₂) ∨
              (e.toFinset ⊆ S₂ ∧ ¬ e.toFinset ⊆ S₁) := by
            intro e he
            rcases e with ⟨a, b⟩
            have hadj : F.Adj a b := (F.mem_edgeFinset).mp he
            have hne : a ≠ b := hadj.ne
            have hsub_to : ∀ x (T : Finset W), x ∈ (s(a, b) : Sym2 W).toFinset → (s(a, b) : Sym2 W).toFinset ⊆ T → x ∈ T :=
              fun x T hx hsub => hsub hx
            by_cases haw : a = w
            · subst haw
              have hbw : b ≠ a := hne.symm
              have hwa : a ∈ S₁ := hw1
              have hwa2 : a ∈ S₂ := hw2
              by_cases hr : G'.Reachable u' ⟨b, hbw⟩
              · refine Or.inl ⟨?_, ?_⟩
                · intro x hx
                  rcases Sym2.mem_toFinset.mp hx |> Sym2.mem_iff.mp with rfl | rfl
                  · exact hwa
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hbw, hr⟩⟩
                · intro hsub
                  have hb2 : b ∈ S₂ := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b))
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂] at hb2
                  rcases hb2 with rfl | ⟨_, hnr⟩
                  · exact hne rfl
                  · exact hnr hr
              · refine Or.inr ⟨?_, ?_⟩
                · intro x hx
                  rcases Sym2.mem_toFinset.mp hx |> Sym2.mem_iff.mp with rfl | rfl
                  · exact hwa2
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hbw, hr⟩⟩
                · intro hsub
                  have hb1 : b ∈ S₁ := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b))
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁] at hb1
                  rcases hb1 with rfl | ⟨_, hr'⟩
                  · exact hne rfl
                  · exact hr hr'
            · by_cases hbw : b = w
              · subst hbw
                by_cases hr : G'.Reachable u' ⟨a, haw⟩
                · refine Or.inl ⟨?_, ?_⟩
                  · intro x hx
                    rcases Sym2.mem_toFinset.mp hx |> Sym2.mem_iff.mp with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨haw, hr⟩⟩
                    · exact hw1
                  · intro hsub
                    have ha2 : a ∈ S₂ := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b))
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂] at ha2
                    rcases ha2 with rfl | ⟨_, hnr⟩
                    · exact hne rfl
                    · exact hnr hr
                · refine Or.inr ⟨?_, ?_⟩
                  · intro x hx
                    rcases Sym2.mem_toFinset.mp hx |> Sym2.mem_iff.mp with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨haw, hr⟩⟩
                    · exact hw2
                  · intro hsub
                    have ha1 : a ∈ S₁ := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b))
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁] at ha1
                    rcases ha1 with rfl | ⟨_, hr'⟩
                    · exact hne rfl
                    · exact hr hr'
              · have hadj' : G'.Adj ⟨a, haw⟩ ⟨b, hbw⟩ := hadj
                have hiff : G'.Reachable u' ⟨a, haw⟩ ↔ G'.Reachable u' ⟨b, hbw⟩ :=
                  ⟨fun h => h.trans hadj'.reachable, fun h => h.trans hadj'.symm.reachable⟩
                by_cases hr : G'.Reachable u' ⟨a, haw⟩
                · refine Or.inl ⟨?_, ?_⟩
                  · intro x hx
                    rcases Sym2.mem_toFinset.mp hx |> Sym2.mem_iff.mp with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨haw, hr⟩⟩
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hbw, hiff.mp hr⟩⟩
                  · intro hsub
                    have ha2 : a ∈ S₂ := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b))
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂] at ha2
                    rcases ha2 with heq | ⟨_, hnr⟩
                    · exact haw heq
                    · exact hnr hr
                · refine Or.inr ⟨?_, ?_⟩
                  · intro x hx
                    rcases Sym2.mem_toFinset.mp hx |> Sym2.mem_iff.mp with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨haw, hr⟩⟩
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hbw, mt hiff.mpr hr⟩⟩
                  · intro hsub
                    have ha1 : a ∈ S₁ := hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b))
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁] at ha1
                    rcases ha1 with heq | ⟨_, hr'⟩
                    · exact haw heq
                    · exact hr hr'
          have he_split := card_edgeFinset_induce_split F S₁ S₂ hsplit
          have hno1 : ¬ ∃ (u : (S₁ : Set W)) (p : (F.induce (S₁ : Set W)).Walk u u), p.IsCycle ∧ d ≤ p.length := by
            rintro ⟨u, p, hp, hplen⟩; obtain ⟨u', q, hq, hqlen⟩ := isCycle_induce_of_subset hp
            exact hno ⟨u', q, hq, hqlen ▸ hplen⟩
          have hno2 : ¬ ∃ (u : (S₂ : Set W)) (p : (F.induce (S₂ : Set W)).Walk u u), p.IsCycle ∧ d ≤ p.length := by
            rintro ⟨u, p, hp, hplen⟩; obtain ⟨u', q, hq, hqlen⟩ := isCycle_induce_of_subset hp
            exact hno ⟨u', q, hq, hqlen ▸ hplen⟩
          have hIH1 := ih S₁.card hS₁_lt (by omega) (F.induce (S₁ : Set W)) (Fintype.card_coe S₁) hno1
          have hIH2 := ih S₂.card hS₂_lt (by omega) (F.induce (S₂ : Set W)) (Fintype.card_coe S₂) hno2
          have hsum : (d - 1) * (S₁.card - 1) + (d - 1) * (S₂.card - 1) = (d - 1) * (n - 1) := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
      · dsimp only [SimpleGraph.Preconnected] at hconn
        push Not at hconn
        rcases hconn with ⟨u, v, huv⟩
        let S₁ : Finset W := Finset.univ.filter fun x => F.Reachable u x
        let S₂ : Finset W := Finset.univ.filter fun x => ¬ F.Reachable u x
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
          (p := fun x => F.Reachable u x)
        change S₁.card + S₂.card = Finset.univ.card at hpart
        rw [Finset.card_univ, hn] at hpart
        have hu1 : u ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
        have hv2 : v ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
        have hS₁_pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨u, hu1⟩
        have hS₂_pos : 1 ≤ S₂.card := Finset.card_pos.mpr ⟨v, hv2⟩
        have hsplit : ∀ e ∈ F.edgeFinset, (e.toFinset ⊆ S₁ ∧ ¬ e.toFinset ⊆ S₂) ∨
            (e.toFinset ⊆ S₂ ∧ ¬ e.toFinset ⊆ S₁) := by
          intro e he
          rcases e with ⟨a, b⟩
          have hadj : F.Adj a b := (F.mem_edgeFinset).mp he
          have hiff : F.Reachable u a ↔ F.Reachable u b :=
            ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
          by_cases hr : F.Reachable u a
          · refine Or.inl ⟨fun x hx => ?_, fun hsub => ?_⟩
            · rcases Sym2.mem_toFinset.mp hx |> Sym2.mem_iff.mp with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiff.mp hr⟩
            · exact (Finset.mem_filter.mp (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)))).2 hr
          · refine Or.inr ⟨fun x hx => ?_, fun hsub => ?_⟩
            · rcases Sym2.mem_toFinset.mp hx |> Sym2.mem_iff.mp with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mt hiff.mpr hr⟩
            · exact hr (Finset.mem_filter.mp (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)))).2
        have he_split := card_edgeFinset_induce_split F S₁ S₂ hsplit
        have hno1 : ¬ ∃ (u : (S₁ : Set W)) (p : (F.induce (S₁ : Set W)).Walk u u), p.IsCycle ∧ d ≤ p.length := by
          rintro ⟨u, p, hp, hplen⟩; obtain ⟨u', q, hq, hqlen⟩ := isCycle_induce_of_subset hp
          exact hno ⟨u', q, hq, hqlen ▸ hplen⟩
        have hno2 : ¬ ∃ (u : (S₂ : Set W)) (p : (F.induce (S₂ : Set W)).Walk u u), p.IsCycle ∧ d ≤ p.length := by
          rintro ⟨u, p, hp, hplen⟩; obtain ⟨u', q, hq, hqlen⟩ := isCycle_induce_of_subset hp
          exact hno ⟨u', q, hq, hqlen ▸ hplen⟩
        have hIH1 := ih S₁.card (by omega) hS₁_pos (F.induce (S₁ : Set W)) (Fintype.card_coe S₁) hno1
        have hIH2 := ih S₂.card (by omega) hS₂_pos (F.induce (S₂ : Set W)) (Fintype.card_coe S₂) hno2
        have hsum : (d - 1) * (S₁.card - 1) + (d - 1) * (S₂.card - 1) ≤ (d - 1) * (n - 1) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (d - 1) (by omega)
        omega

/-- **Theorem W6 (Erdős–Gallai Cycle Theorem, 1959):** for `d ≥ 3`, any `n`-vertex simple
graph (`n ≥ 1`) with no simple cycle of length `≥ d` has `2 * |E(F)| ≤ (d - 1) * (n - 1)`. -/
theorem erdos_gallai_cycle_edges_le {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] {d : ℕ} (hd : 3 ≤ d)
    (hn : 1 ≤ Fintype.card W)
    (hno : ¬ ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ d ≤ p.length) :
    2 * F.edgeFinset.card ≤ (d - 1) * (Fintype.card W - 1) :=
  erdos_gallai_aux d hd (Fintype.card W) hn F rfl hno

/-- **Theorem W7 (Woodall 1972, Theorem 4 — Full Self-Contained Proof):** any simple graph on
`n ≥ 3` vertices with strictly more than `⌊n² / 4⌋` edges contains simple cycles of every length
`ℓ` with `3 ≤ ℓ ≤ ⌊(n + 3) / 2⌋`. -/
theorem woodall_thm4_cycles {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj]
    (hn : 3 ≤ Fintype.card W)
    (he : Fintype.card W * Fintype.card W / 4 < F.edgeFinset.card)
    {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hℓ_hi : ℓ ≤ (Fintype.card W + 3) / 2) :
    ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = ℓ := by
  let n := Fintype.card W
  let d := (n + 3) / 2
  have hd : 3 ≤ d := by dsimp only [d, n]; omega
  have he_le : (d - 1) * (n - 1) ≤ 2 * (n * n / 4) := by
    let q := n / 2
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hnq : n = 2 * q := by omega
      have hdm : d - 1 = q := by dsimp only [d, q]; omega
      have hdiv : n * n / 4 = q * q := by
        have hsq : n * n = 4 * (q * q) := by
          rw [hnq, Nat.mul_assoc 2 q, Nat.mul_left_comm q 2 q, ← Nat.mul_assoc 2 2]
        rw [hsq]; exact Nat.mul_div_right _ (by decide)
      rw [hdm, hdiv, hnq]
      have hsub : q * (2 * q - 1) ≤ q * (2 * q) := Nat.mul_le_mul_left q (by omega)
      have hmul : q * (2 * q) = 2 * (q * q) := by rw [Nat.mul_left_comm]
      exact hsub.trans_eq hmul
    · have hnq : n = 2 * q + 1 := by omega
      have hdm : d - 1 = q + 1 := by dsimp only [d, q]; omega
      have hn1 : n - 1 = 2 * q := by omega
      have hdiv : n * n / 4 = q * q + q := by
        have hsq : n * n = 4 * (q * q + q) + 1 := by
          rw [hnq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          have h4q : 2 * q * (2 * q) = 4 * (q * q) := by
            rw [Nat.mul_assoc 2 q, Nat.mul_left_comm q 2 q, ← Nat.mul_assoc 2 2]
          omega
        rw [hsq]; omega
      rw [hdm, hn1, hdiv]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm q 2 q]
  have hcyc_ge : ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ d ≤ p.length := by
    by_contra hno
    have hbound := erdos_gallai_cycle_edges_le F hd (by omega) hno
    change 2 * F.edgeFinset.card ≤ (d - 1) * (n - 1) at hbound
    dsimp only [n] at he_le hbound
    omega
  rcases hcyc_ge with ⟨u0, p0, hp0, hlen0⟩
  exact pancyclic_le_cycle_of_edges_gt F hn he ⟨u0, p0, hp0, rfl⟩ hℓ3 (hℓ_hi.trans hlen0)

/-- **Corollary W0 (`WoodallThm4Prop k` discharged unconditionally):** any `C_{2k}`-free simple
graph (`k ≥ 3`) on `n ≥ 4k - 3` vertices has at most `⌊n² / 4⌋` edges. -/
theorem woodall_thm4_c2kfree {k : ℕ} (hk : 3 ≤ k)
    {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hn : 4 * k - 3 ≤ Fintype.card W)
    (hC2k : ¬ ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = 2 * k) :
    F.edgeFinset.card ≤ Fintype.card W * Fintype.card W / 4 := by
  by_contra hgt
  have hlt := Nat.lt_of_not_le hgt
  exact hC2k (woodall_thm4_cycles F (by omega) hlt (ℓ := 2 * k) (by omega) (by omega))

end

end KGLow

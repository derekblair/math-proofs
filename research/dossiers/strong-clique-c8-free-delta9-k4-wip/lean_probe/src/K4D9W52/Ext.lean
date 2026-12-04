module

public import K4D9W61.Comp

/-!
K4D9W52.Ext — the exterior of cell (5,2) at Δ = 9, bands E = 5, 6 (native, Neon review pending). With |Wset| ≤ 6
(`K4D9W61.Comp.wset_le6`, T = 2) and E ≥ 4 avoiding C-edges, some exterior vertex lies on two of them (handshake:
Σ_{v ∈ W} deg = 2E ≤ |W| would follow otherwise), so the exterior contains C-edges a – v – c with a, v, c distinct
(an induced C-path or a C-triangle on {a, v, c}).
-/

@[expose] public section
namespace K4D9W52
open SimpleGraph KGen K4D9P.Cell43

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem two_edges (C : Finset (Sym2 V)) (U : Finset V) (hloop : ∀ v, s(v, v) ∉ C) (hW : (Wset C U).card ≤ 6)
    (hE : 4 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card) :
    ∃ v a c : V, v ∉ U ∧ a ∉ U ∧ c ∉ U ∧ a ≠ v ∧ c ≠ v ∧ a ≠ c ∧ s(v, a) ∈ C ∧ s(v, c) ∈ C := by
  classical
  set CE := C.filter fun e => ∀ v ∈ e, v ∉ U with hCE
  by_contra hno
  have hdeg : ∀ v ∈ Wset C U, (CE.filter (v ∈ ·)).card ≤ 1 := by
    intro v _
    by_contra h
    push Not at h
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h
    obtain ⟨hxCE, hvx⟩ := Finset.mem_filter.1 hx
    obtain ⟨hyCE, hvy⟩ := Finset.mem_filter.1 hy
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hvx
    obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 hvy
    obtain ⟨hxC, hxU⟩ := Finset.mem_filter.1 hxCE
    obtain ⟨hyC, hyU⟩ := Finset.mem_filter.1 hyCE
    apply hno
    refine ⟨v, a, c, hxU v (Sym2.mem_mk_left _ _), hxU a (Sym2.mem_mk_right _ _), hyU c (Sym2.mem_mk_right _ _),
      ?_, ?_, ?_, hxC, hyC⟩
    · rintro rfl; exact hloop _ hxC
    · rintro rfl; exact hloop _ hyC
    · rintro rfl; exact hxy rfl
  have hsum : ∑ v ∈ Wset C U, (CE.filter (v ∈ ·)).card = ∑ e ∈ CE, 2 := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.card_filter]
    obtain ⟨heC, heU⟩ := Finset.mem_filter.1 he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by rintro rfl; exact hloop _ heC
      have hf : (Wset C U).filter (· ∈ s(x, y)) = {x, y} := by
        ext z
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨wset_cover C U _ _ heC (heU _ (Sym2.mem_mk_left _ _)) (heU _ (Sym2.mem_mk_right _ _)), Or.inl rfl⟩
          · exact ⟨wset_cover C U _ _ (by rwa [Sym2.eq_swap]) (heU _ (Sym2.mem_mk_right _ _))
              (heU _ (Sym2.mem_mk_left _ _)), Or.inr rfl⟩
      rw [hf, Finset.card_pair hxy]
  have hle := Finset.sum_le_sum hdeg
  rw [hsum] at hle
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
  omega

/-- three labelled exterior vertices `e 0 – e 1 – e 2` with both path edges in C -/
theorem path_label (C : Finset (Sym2 V)) (U : Finset V) (hloop : ∀ v, s(v, v) ∉ C) (hW : (Wset C U).card ≤ 6)
    (hE : 4 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card) :
    ∃ e : Nat → V, (∀ a < 3, ∀ b < 3, e a = e b → a = b) ∧ (∀ a < 3, e a ∉ U) ∧
      s(e 0, e 1) ∈ C ∧ s(e 1, e 2) ∈ C := by
  obtain ⟨v, a, c, hv, ha, hc, hav, hcv, hac, h1, h2⟩ := two_edges C U hloop hW hE
  refine ⟨fun i => if i = 0 then a else if i = 1 then v else c, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
      rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl <;> simp_all
  · intro x hx
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;> simpa
  · show s(a, v) ∈ C
    rw [Sym2.eq_swap]; exact h1
  · show s(v, c) ∈ C
    exact h2

end K4D9W52
end

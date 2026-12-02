module

public import K4D10Y.H8.Top
public import K4D10Y.Cell34

/-!
K4D10Y.Q8 — no 8-set spans ≥ 20 C-edges when every 7-set spans ≤ 17 (C₈-free G; native, Neon review pending).
Relabel Q as 0…7; C[Q] has ≤ 8 non-edges (≥ 20 of 28 pairs) and min degree ≥ 3 (deleting a vertex leaves a 7-set with
≤ 17 edges), so the kernel-checked certificate `K4D10Y.H8.ham8` gives a Hamilton cycle of C[Q], a C₈ in G.
(Erdős 1962: a non-Hamiltonian 8-vertex graph with δ ≥ 3 has ≤ 19 edges.) Consequence: `big34_of_9`.
-/

@[expose] public section
namespace K4D10Y
open SimpleGraph KGen K4D10M K4D10G.Cell43 K4D10F K4D10S.PC K4D10Y.HC

variable {V : Type*} [Fintype V] [DecidableEq V]

section
variable (Q : Finset V) (hQ : Q.card = 8)

noncomputable def E8 (i : Nat) : V :=
  if h : i < 8 then ((Q.equivFinOfCardEq hQ).symm ⟨i, h⟩).1 else ((Q.equivFinOfCardEq hQ).symm ⟨0, by omega⟩).1

theorem E8_mem (i : Nat) : E8 Q hQ i ∈ Q := by
  unfold E8; split_ifs <;> exact Subtype.property _

theorem E8_inj {i j : Nat} (hi : i < 8) (hj : j < 8) (h : E8 Q hQ i = E8 Q hQ j) : i = j := by
  unfold E8 at h
  rw [dif_pos hi, dif_pos hj] at h
  have := (Q.equivFinOfCardEq hQ).symm.injective (Subtype.ext h)
  exact congrArg Fin.val this

theorem E8_surj (v : V) (hv : v ∈ Q) : ∃ i, i < 8 ∧ E8 Q hQ i = v := by
  refine ⟨((Q.equivFinOfCardEq hQ) ⟨v, hv⟩).val, ((Q.equivFinOfCardEq hQ) ⟨v, hv⟩).isLt, ?_⟩
  unfold E8
  rw [dif_pos ((Q.equivFinOfCardEq hQ) ⟨v, hv⟩).isLt]
  simp

variable (H : SimpleGraph V) [DecidableRel H.Adj]

noncomputable def g8 (a b : Nat) : Bool := by
  classical
  exact if a < 8 ∧ b < 8 then decide (H.Adj (E8 Q hQ a) (E8 Q hQ b)) else false

theorem g8_true {a b : Nat} : g8 Q hQ H a b = true ↔ a < 8 ∧ b < 8 ∧ H.Adj (E8 Q hQ a) (E8 Q hQ b) := by
  classical
  unfold g8
  split_ifs with h
  · simp [h]
  · simp only [Bool.false_eq_true, false_iff]; intro h'; exact h ⟨h'.1, h'.2.1⟩

theorem g8_symm (a b : Nat) : g8 Q hQ H a b = g8 Q hQ H b a := by
  apply Bool.eq_iff_iff.mpr
  rw [g8_true, g8_true]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

theorem allPairs8_nodup : (allPairs 8).Nodup := by decide
theorem allPairs8_lt : ∀ p ∈ allPairs 8, p.1 < p.2 ∧ p.2 < 8 := by decide

theorem nonedges8_le (M : Finset (Sym2 V)) (hM8 : M.card ≤ 8)
    (hM : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ H.Adj p q → s(p, q) ∈ M) : nonedges 8 (g8 Q hQ H) ≤ 8 := by
  classical
  unfold nonedges
  set L := (allPairs 8).filter (fun p => !g8 Q hQ H p.1 p.2)
  have hnd : L.Nodup := allPairs8_nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine le_trans (Finset.card_le_card_of_injOn (fun p => s(E8 Q hQ p.1, E8 Q hQ p.2)) ?_ ?_) hM8
  · intro p hp
    have hp' := List.mem_toFinset.1 hp
    obtain ⟨hpa, hpg⟩ := List.mem_filter.1 hp'
    have hlt := allPairs8_lt p hpa
    refine hM _ (E8_mem Q hQ _) _ (E8_mem Q hQ _) (fun e => ?_) (fun hadj => ?_)
    · have := E8_inj Q hQ (by omega) hlt.2 e; omega
    · have : g8 Q hQ H p.1 p.2 = true := (g8_true Q hQ H).2 ⟨by omega, hlt.2, hadj⟩
      simp [this] at hpg
  · intro p hp r hr h
    have hp' := allPairs8_lt p (List.mem_filter.1 (List.mem_toFinset.1 hp)).1
    have hr' := allPairs8_lt r (List.mem_filter.1 (List.mem_toFinset.1 hr)).1
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := E8_inj Q hQ (by omega) (by omega) h1
      have := E8_inj Q hQ (by omega) (by omega) h2
      exact Prod.ext (by omega) (by omega)
    · have := E8_inj Q hQ (by omega) (by omega) h1
      have := E8_inj Q hQ (by omega) (by omega) h2
      omega

theorem hatV' (v : Nat) (p : Nat × Nat) : atV v p = true ↔ p.1 = v ∨ p.2 = v := by simp [atV]

theorem nonedgesAt8_lt (hdeg : ∀ x ∈ Q, 3 ≤ (Q.filter (H.Adj x)).card) (v : Nat) :
    nonedgesAt 8 (g8 Q hQ H) v < 5 := by
  classical
  unfold nonedgesAt
  set L := (allPairs 8).filter (fun p => atV v p && !g8 Q hQ H p.1 p.2)
  have hnd : L.Nodup := allPairs8_nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  by_cases hv : v < 8
  · set x := E8 Q hQ v
    have hx : x ∈ Q := E8_mem Q hQ v
    have hle : ((Q.erase x).filter fun y => ¬ H.Adj x y).card ≤ 4 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Q.erase x) (H.Adj x)
      have h2 : (Q.erase x).filter (H.Adj x) = Q.filter (H.Adj x) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨-, hy⟩, h⟩; exact ⟨hy, h⟩
        · rintro ⟨hy, h⟩; exact ⟨⟨fun e => H.loopless.irrefl x (e ▸ h), hy⟩, h⟩
      rw [h2, Finset.card_erase_of_mem hx, hQ] at h1
      have := hdeg x hx
      omega
    let oth : Nat × Nat → Nat := fun p => if p.1 = v then p.2 else p.1
    have hatV : ∀ p : Nat × Nat, atV v p = true ↔ p.1 = v ∨ p.2 = v := fun p => by
      simp [atV]
    refine lt_of_le_of_lt (le_trans (Finset.card_le_card_of_injOn (fun p => E8 Q hQ (oth p))
      (t := (Q.erase x).filter fun y => ¬ H.Adj x y) ?_ ?_) hle) (by omega)
    · intro p hp
      obtain ⟨hpa, hpg⟩ := List.mem_filter.1 (List.mem_toFinset.1 hp)
      have hlt := allPairs8_lt p hpa
      rw [Bool.and_eq_true] at hpg
      obtain ⟨hpv, hpg⟩ := hpg
      have hpv' := (hatV p).1 hpv
      have hoth : oth p ≠ v ∧ oth p < 8 := by
        simp only [oth]; split_ifs with h <;> omega
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun e => hoth.1 (E8_inj Q hQ hoth.2 hv e),
        E8_mem Q hQ _⟩, fun hadj0 => ?_⟩)
      have hadj : H.Adj x (E8 Q hQ (oth p)) := hadj0
      have hg : g8 Q hQ H p.1 p.2 = true := by
        rcases hpv' with h | h
        · have h' : oth p = p.2 := by simp only [oth]; rw [if_pos h]
          rw [h'] at hadj
          exact (g8_true Q hQ H).2 ⟨by omega, hlt.2, by rw [h]; exact hadj⟩
        · have h0 : p.1 ≠ v := by omega
          have h' : oth p = p.1 := by simp only [oth]; rw [if_neg h0]
          rw [h'] at hadj
          exact (g8_true Q hQ H).2 ⟨by omega, hlt.2, by rw [h]; exact hadj.symm⟩
      simp [hg] at hpg
    · intro p hp r hr h
      obtain ⟨hpa, hpg⟩ := List.mem_filter.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hp))
      obtain ⟨hra, hrg⟩ := List.mem_filter.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hr))
      have hlp := allPairs8_lt p hpa
      have hlr := allPairs8_lt r hra
      rw [Bool.and_eq_true] at hpg hrg
      have hp' := (hatV p).1 hpg.1
      have hr' := (hatV r).1 hrg.1
      have hop : oth p < 8 := by simp only [oth]; split_ifs <;> omega
      have hor : oth r < 8 := by simp only [oth]; split_ifs <;> omega
      have he := E8_inj Q hQ hop hor h
      simp only [oth] at he
      apply Prod.ext <;> split_ifs at he <;> omega
  · have hL : L = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have hlt := allPairs8_lt p hp
      have : atV v p = false := by
        cases h : atV v p
        · rfl
        · have := (hatV' v p).1 h; omega
      simp [this]
    rw [hL]; simp

end

theorem q8_false (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (Q : Finset V) (hQ : Q.card = 8) (h20 : 20 ≤ (inK C Q).card)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) : False := by
  classical
  set H := edgeInducedGraph G C hC.1 with hH
  have hfree := free_of G hC8
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (G.mem_edgeSet.1 (hC.1 _ h))
  let P := Q.sym2 \ Q.image fun a => s(a, a)
  have hSP : inK C Q ⊆ P := by
    intro x hx
    obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
    induction x using Sym2.ind with
    | _ v w =>
      refine Finset.mem_sdiff.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨hall v (Sym2.mem_mk_left v w),
        hall w (Sym2.mem_mk_right v w)⟩, ?_⟩
      intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      have hvw : v = w := by
        rcases Sym2.eq_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
      subst hvw; exact hloop _ hxC
  have hPc : P.card = 28 := by
    show (Q.sym2 \ Q.image fun a => s(a, a)).card = 28
    rw [pairs_card, hQ]; decide
  have hM8 : (P \ inK C Q).card ≤ 8 := by rw [Finset.card_sdiff_of_subset hSP]; omega
  have hM : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ¬ H.Adj p q → s(p, q) ∈ P \ inK C Q := by
    intro p hp q hq hpq hn
    refine Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨hp, hq⟩, ?_⟩, ?_⟩
    · intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      rcases Sym2.eq_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hpq (by rw [← h1, ← h2])
    · intro h
      exact hn (Finset.mem_filter.1 h).1
  have hdeg : ∀ x ∈ Q, 3 ≤ (Q.filter (H.Adj x)).card := by
    intro x hx
    have h7 := hsp (Q.erase x) (by rw [Finset.card_erase_of_mem hx, hQ])
    have hsub : inK C Q ⊆ inK C (Q.erase x) ∪ (Q.filter (H.Adj x)).image (fun y => s(x, y)) := by
      intro e he
      obtain ⟨heC, hall⟩ := Finset.mem_filter.1 he
      induction e using Sym2.ind with
      | _ a b =>
        by_cases hxe : x ∈ s(a, b)
        · rw [Finset.mem_union]; right
          rcases Sym2.mem_iff.1 hxe with rfl | rfl
          · exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hall b (Sym2.mem_mk_right _ _), (heC : H.Adj x b)⟩, rfl⟩
          · refine Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨hall a (Sym2.mem_mk_left _ _), ?_⟩, Sym2.eq_swap⟩
            show s(x, a) ∈ C
            rw [Sym2.eq_swap]; exact heC
        · rw [Finset.mem_union]; left
          exact Finset.mem_filter.2 ⟨heC, fun v hv => Finset.mem_erase.2 ⟨fun e => hxe (e ▸ hv), hall v hv⟩⟩
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := Finset.card_image_le (s := Q.filter (H.Adj x)) (f := fun y => s(x, y))
    omega
  obtain ⟨w, hok, hw⟩ := K4D10Y.H8.ham8 (g8 Q hQ H) (g8_symm Q hQ H) (nonedges8_le Q hQ H _ hM8 hM)
    (nonedgesAt8_lt Q hQ H hdeg)
  simp only [ok8, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hlen, hhl⟩, hnd⟩, hlt⟩ := hok
  rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨r, t⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hhl
  subst hhl
  simp only [walk] at hw
  have hnd' : [a1, a2, a3, a4, a5, a6, a7, a0].Nodup := K4D10M.K7.nodup_of_nodupN _ hnd
  have hm := hnd'.map_on (f := E8 Q hQ) (fun x hx y hy e => E8_inj Q hQ (hlt x (List.mem_cons_of_mem _ hx))
    (hlt y (List.mem_cons_of_mem _ hy)) e)
  simp only [List.map_cons, List.map_nil] at hm
  have adj : ∀ {a b}, g8 Q hQ H a b = true → G.Adj (E8 Q hQ a) (E8 Q hQ b) := fun h =>
    G.mem_edgeSet.1 (hC.1 _ ((g8_true Q hQ H).1 h).2.2)
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hw
  exact hfree (c8_list G _ _ _ _ _ _ _ _ hm (adj w2) (adj w3) (adj w4) (adj w5) (adj w6) (adj w7) (adj w8) (adj w1))

/-- `Big34` restricted to a 9-vertex exterior component. -/
def Big34_9 (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) : Prop :=
  ∀ U : Finset V, U.card = 3 → compHalfSum (edgeInducedGraph G C hC.1) U = 4 →
    (∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) →
    ∀ Q : Finset V, Q.card = 9 → (∀ q ∈ Q, q ∉ U) →
      (∀ e ∈ C, (∀ v ∈ e, v ∉ U) → ∀ v ∈ e, v ∈ Q) →
      20 + (inducedEdges G U).card ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card → C.card ≤ 49

theorem big34_of_9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (h9 : Big34_9 G C hC) : Big34 G C hC := by
  intro U hU ht hsp Q hQ hQU hQin h20
  rcases hQ with hQ | hQ
  · exfalso
    refine q8_false G hC8 C hC Q hQ ?_ hsp
    have hs : (C.filter fun e => ∀ v ∈ e, v ∉ U) ⊆ inK C Q := fun e he =>
      Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he).1, hQin e (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 he).2⟩
    have := Finset.card_le_card hs
    omega
  · exact h9 U hU ht hsp Q hQ hQU hQin h20

end K4D10Y
end

module

public import K4D12.W2aCyc
public import KGLow.Step5Bipartite_Sharp
public import KGen.UnifiedAccounting

/-!
  `K4D11.Realize`: realizer helpers for the cells `(5,2)` and sparse `(4,3)` (`PROOF_K4D11.md` §7, §9):
  the sharp common-neighbour bound for an `F`-pair, a `C₈` from a 4-cycle `w₁w₂w₃w₄` of `U` whose
  steps have realizer sets of sizes `≥ 1, 2, 3, 4`, and a `C₄` of non-edges among four vertices of
  `U` with `n ≥ 6` whenever `G[U]` is a matching. Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow K4D12

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

@[expose] public section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma nodup4 {α : Type*} {a b c d : α} (h : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at h
  tauto

/-- External common neighbours of `a, b`. -/
abbrev Rz (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (a b : V) : Finset V :=
  (G.neighborFinset a ∩ G.neighborFinset b) \ U

lemma mem_Rz {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {a b r : V}
    (h : r ∈ Rz G U a b) : G.Adj a r ∧ G.Adj b r ∧ r ∉ U := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
  obtain ⟨h3, h4⟩ := Finset.mem_inter.mp h1
  exact ⟨(G.mem_neighborFinset _ _).mp h3, (G.mem_neighborFinset _ _).mp h4, h2⟩

/-- Sharp lemma for an `F`-pair of `U`: `min(n_a, n_b) ≤ |R(a,b)| + 2`. -/
theorem realize {G : SimpleGraph V} [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    {C : Finset (Sym2 V)} (hC : CCKP43M.IsStrongCliqueSet G C) {U : Finset V} {a b : V}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    min (extNbrs C U a).card (extNbrs C U b).card ≤ (Rz G U a b).card + 2 :=
  common_neighbors_ge_of_nonadj_sharp (by decide : 3 ≤ 4) hC8 hC ha hb hab hn
    (A_x := extNbrs C U a) (A_y := extNbrs C U b)
    (Finset.disjoint_left.mpr fun _ h => (Finset.mem_filter.mp h).2.1)
    (Finset.disjoint_left.mpr fun _ h => (Finset.mem_filter.mp h).2.1)
    (fun _ h => (Finset.mem_filter.mp h).2.2) (fun _ h => (Finset.mem_filter.mp h).2.2)

/-- `realize` with a common lower bound `k ≤ n_a, n_b`. -/
theorem realize_ge {G : SimpleGraph V} [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    {C : Finset (Sym2 V)} (hC : CCKP43M.IsStrongCliqueSet G C) {U : Finset V} {a b : V}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (hn : ¬ G.Adj a b) {k : ℕ}
    (hka : k ≤ (extNbrs C U a).card) (hkb : k ≤ (extNbrs C U b).card) :
    k ≤ (Rz G U a b).card + 2 :=
  le_trans (le_min hka hkb) (realize hC8 hC ha hb hab hn)

/-- A 4-cycle `w₁w₂w₃w₄` of `U` with realizer sets of sizes `≥ 1, 2, 3, 4` closes a `C₈`. -/
theorem c8_of_c4_realizers {G : SimpleGraph V} [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    {U : Finset V} {w1 w2 w3 w4 : V} (hw1 : w1 ∈ U) (hw2 : w2 ∈ U) (hw3 : w3 ∈ U) (hw4 : w4 ∈ U)
    (hnd : [w1, w2, w3, w4].Nodup) {R1 R2 R3 R4 : Finset V}
    (hR1 : ∀ r ∈ R1, G.Adj w1 r ∧ G.Adj w2 r ∧ r ∉ U) (hR2 : ∀ r ∈ R2, G.Adj w2 r ∧ G.Adj w3 r ∧ r ∉ U)
    (hR3 : ∀ r ∈ R3, G.Adj w3 r ∧ G.Adj w4 r ∧ r ∉ U) (hR4 : ∀ r ∈ R4, G.Adj w4 r ∧ G.Adj w1 r ∧ r ∉ U)
    (c1 : 1 ≤ R1.card) (c2 : 2 ≤ R2.card) (c3 : 3 ≤ R3.card) (c4 : 4 ≤ R4.card) : False := by
  obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (by omega : 0 < R1.card)
  obtain ⟨r2, hr2, hr21⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {r1}) (t := R2) (by rw [Finset.card_singleton]; omega)
  obtain ⟨r3, hr3, hr3n⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {r1, r2}) (t := R3) (lt_of_le_of_lt Finset.card_le_two (by omega))
  obtain ⟨r4, hr4, hr4n⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {r1, r2, r3}) (t := R4) (lt_of_le_of_lt Finset.card_le_three (by omega))
  obtain ⟨a1, b1, u1⟩ := hR1 r1 hr1
  obtain ⟨a2, b2, u2⟩ := hR2 r2 hr2
  obtain ⟨a3, b3, u3⟩ := hR3 r3 hr3
  obtain ⟨a4, b4, u4⟩ := hR4 r4 hr4
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hr21 hr3n hr4n
  obtain ⟨hr31, hr32⟩ := hr3n
  obtain ⟨hr41, hr42, hr43⟩ := hr4n
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := nodup4 hnd
  have e : ∀ {r w : V}, r ∉ U → w ∈ U → r ≠ w := fun hr hw h => by subst h; exact hr hw
  refine c8_of_vertices hC8 (x0 := w1) (x1 := r1) (x2 := w2) (x3 := r2) (x4 := w3) (x5 := r3)
    (x6 := w4) (x7 := r4) ?_ a1 b1.symm a2 b2.symm a3 b3.symm a4 b4.symm
  have := e u1 hw1; have := e u1 hw2; have := e u1 hw3; have := e u1 hw4
  have := e u2 hw1; have := e u2 hw2; have := e u2 hw3; have := e u2 hw4
  have := e u3 hw1; have := e u3 hw2; have := e u3 hw3; have := e u3 hw4
  have := e u4 hw1; have := e u4 hw2; have := e u4 hw3; have := e u4 hw4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true]
  repeat' apply And.intro
  all_goals first | assumption | exact not_false | exact Ne.symm ‹_› | (intro h; subst h; contradiction)

/-- A 4-cycle of non-edges on four vertices of `U` with `n ≥ 6` closes a `C₈`. -/
theorem c4F {G : SimpleGraph V} [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    {C : Finset (Sym2 V)} (hC : CCKP43M.IsStrongCliqueSet G C) {U : Finset V} {a b c d : V}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) (hnd : [a, b, c, d].Nodup)
    (nab : ¬ G.Adj a b) (nbc : ¬ G.Adj b c) (ncd : ¬ G.Adj c d) (nda : ¬ G.Adj d a)
    (na : 6 ≤ (extNbrs C U a).card) (nb : 6 ≤ (extNbrs C U b).card)
    (nc : 6 ≤ (extNbrs C U c).card) (nd : 6 ≤ (extNbrs C U d).card) : False := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := nodup4 hnd
  have r1 := realize_ge hC8 hC ha hb d12 nab na nb
  have r2 := realize_ge hC8 hC hb hc d23 nbc nb nc
  have r3 := realize_ge hC8 hC hc hd d34 ncd nc nd
  have r4 := realize_ge hC8 hC hd ha (Ne.symm d14) nda nd na
  exact c8_of_c4_realizers hC8 ha hb hc hd hnd (R1 := Rz G U a b) (R2 := Rz G U b c)
    (R3 := Rz G U c d) (R4 := Rz G U d a) (fun r h => mem_Rz h) (fun r h => mem_Rz h)
    (fun r h => mem_Rz h) (fun r h => mem_Rz h) (by omega) (by omega) (by omega) (by omega)

/-- If `G[U]` is a matching (no vertex of `U` has two `G`-neighbours in `U`), four distinct vertices
of `U` with `n ≥ 6` span a 4-cycle of non-edges, hence a `C₈`. -/
theorem c4_of_matching {G : SimpleGraph V} [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    {C : Finset (Sym2 V)} (hC : CCKP43M.IsStrongCliqueSet G C) {U : Finset V}
    (hm : ∀ y ∈ U, ∀ x ∈ U, ∀ z ∈ U, G.Adj y x → G.Adj y z → x = z)
    {w1 w2 w3 w4 : V} (hw1 : w1 ∈ U) (hw2 : w2 ∈ U) (hw3 : w3 ∈ U) (hw4 : w4 ∈ U)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h14 : w1 ≠ w4) (h23 : w2 ≠ w3) (h24 : w2 ≠ w4) (h34 : w3 ≠ w4)
    (hn1 : 6 ≤ (extNbrs C U w1).card) (hn2 : 6 ≤ (extNbrs C U w2).card)
    (hn3 : 6 ≤ (extNbrs C U w3).card) (hn4 : 6 ≤ (extNbrs C U w4).card) : False := by
  by_cases a12 : G.Adj w1 w2
  · by_cases a13 : G.Adj w1 w3
    · exact absurd (hm w1 hw1 w2 hw2 w3 hw3 a12 a13) h23
    · by_cases a14 : G.Adj w1 w4
      · exact absurd (hm w1 hw1 w2 hw2 w4 hw4 a12 a14) h24
      · by_cases a23 : G.Adj w2 w3
        · exact absurd (hm w2 hw2 w1 hw1 w3 hw3 a12.symm a23) h13
        · by_cases a24 : G.Adj w2 w4
          · exact absurd (hm w2 hw2 w1 hw1 w4 hw4 a12.symm a24) h14
          · exact c4F hC8 hC hw1 hw3 hw2 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a13 (fun h => a23 h.symm) a24 (fun h => a14 h.symm) hn1 hn3 hn2 hn4
  · by_cases a13 : G.Adj w1 w3
    · by_cases a14 : G.Adj w1 w4
      · exact absurd (hm w1 hw1 w3 hw3 w4 hw4 a13 a14) h34
      · by_cases a23 : G.Adj w2 w3
        · exact absurd (hm w3 hw3 w1 hw1 w2 hw2 a13.symm a23.symm) h12
        · by_cases a24 : G.Adj w2 w4
          · by_cases a34 : G.Adj w3 w4
            · exact absurd (hm w3 hw3 w1 hw1 w4 hw4 a13.symm a34) h14
            · exact c4F hC8 hC hw1 hw2 hw3 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a23 a34 (fun h => a14 h.symm) hn1 hn2 hn3 hn4
          · by_cases a34 : G.Adj w3 w4
            · exact absurd (hm w3 hw3 w1 hw1 w4 hw4 a13.symm a34) h14
            · exact c4F hC8 hC hw1 hw2 hw3 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a23 a34 (fun h => a14 h.symm) hn1 hn2 hn3 hn4
    · by_cases a14 : G.Adj w1 w4
      · by_cases a23 : G.Adj w2 w3
        · by_cases a24 : G.Adj w2 w4
          · exact absurd (hm w2 hw2 w3 hw3 w4 hw4 a23 a24) h34
          · by_cases a34 : G.Adj w3 w4
            · exact absurd (hm w3 hw3 w2 hw2 w4 hw4 a23.symm a34) h24
            · exact c4F hC8 hC hw1 hw2 hw4 hw3 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a24 (fun h => a34 h.symm) (fun h => a13 h.symm) hn1 hn2 hn4 hn3
        · by_cases a24 : G.Adj w2 w4
          · exact absurd (hm w4 hw4 w1 hw1 w2 hw2 a14.symm a24.symm) h12
          · by_cases a34 : G.Adj w3 w4
            · exact absurd (hm w4 hw4 w1 hw1 w3 hw3 a14.symm a34.symm) h13
            · exact c4F hC8 hC hw1 hw2 hw4 hw3 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a24 (fun h => a34 h.symm) (fun h => a13 h.symm) hn1 hn2 hn4 hn3
      · by_cases a23 : G.Adj w2 w3
        · by_cases a24 : G.Adj w2 w4
          · exact absurd (hm w2 hw2 w3 hw3 w4 hw4 a23 a24) h34
          · by_cases a34 : G.Adj w3 w4
            · exact absurd (hm w3 hw3 w2 hw2 w4 hw4 a23.symm a34) h24
            · exact c4F hC8 hC hw1 hw2 hw4 hw3 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a24 (fun h => a34 h.symm) (fun h => a13 h.symm) hn1 hn2 hn4 hn3
        · by_cases a24 : G.Adj w2 w4
          · by_cases a34 : G.Adj w3 w4
            · exact absurd (hm w4 hw4 w2 hw2 w3 hw3 a24.symm a34.symm) h23
            · exact c4F hC8 hC hw1 hw2 hw3 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a23 a34 (fun h => a14 h.symm) hn1 hn2 hn3 hn4
          · exact c4F hC8 hC hw1 hw3 hw2 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a13 (fun h => a23 h.symm) a24 (fun h => a14 h.symm) hn1 hn3 hn2 hn4

end
end K4D11

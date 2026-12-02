module

public import K4D10M.Classes

/-!
K4D10M.Class15 — §M (7,0) classes 5 and 1 (PROOF_K4D10 §M), as explicit-witness Mathlib lemmas (native, Neon review pending).
U-vertices are `u : Fin 7 → V` (injective, none in W); X-sets are C-neighbourhoods inside W.
* `class5`: G[U] ⊇ path u5–u4–u6, u0 ≁ u4, u5, u6; |X0| ≥ 10, |X4| ≥ 8, |X5|, |X6| ≥ 9; all G-neighbours of u0 lie in a set
  N0 with |N0| ≤ 10. Then C8.
* `class1`: u0 ~ u1, {u0, u1} complete to {u2, u3, u4}, u5 ~ u6, u2 u3 nonadjacent, u5, u6 ≁ u2, u3, u4;
  |X2|, |X3|, |X4| ≥ 8 and |X5|, |X6| ≥ 3. Then C8. (Only these hypotheses are used; the "at cap" facts in §M are not needed.)
-/

@[expose] public section
namespace K4D10M
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V]

theorem exists_ne3 (s : Finset V) (hs : 3 < s.card) (a c d : V) : ∃ b ∈ s, b ≠ a ∧ b ≠ c ∧ b ≠ d := by
  have h1 : 2 < (s.erase d).card := by have := Finset.pred_card_le_card_erase (s := s) (a := d); omega
  obtain ⟨b, hb, h1, h2⟩ := exists_ne2 (s.erase d) h1 a c
  exact ⟨b, Finset.mem_of_mem_erase hb, h1, h2, Finset.ne_of_mem_erase hb⟩

theorem exists_ne1 (s : Finset V) (hs : 1 < s.card) (a : V) : ∃ b ∈ s, b ≠ a := by
  have h1 : 0 < (s.erase a).card := by have := Finset.pred_card_le_card_erase (s := s) (a := a); omega
  obtain ⟨b, hb⟩ := Finset.card_pos.1 h1
  exact ⟨b, Finset.mem_of_mem_erase hb, Finset.ne_of_mem_erase hb⟩

variable (G C : SimpleGraph V) [DecidableRel G.Adj]

/-- common G-neighbours of s and t inside W -/
def CN (W : Finset V) (s t : V) : Finset V := W.filter (fun w => G.Adj s w ∧ G.Adj t w)

theorem mem_CN {W : Finset V} {s t w : V} : w ∈ CN G W s t ↔ w ∈ W ∧ G.Adj s w ∧ G.Adj t w := by
  simp [CN]

/-- SL in the form used by both classes: the common W-neighbourhood is at least min(|Xs|, |Xt|) − 2 -/
theorem sl_cn (hsc : SC G C) (W : Finset V) (s t : V) (hst : s ≠ t) (hn : ¬ G.Adj s t) (Xs Xt : Finset V)
    (hXs : ∀ w ∈ Xs, C.Adj s w ∧ w ∈ W) (hXt : ∀ w ∈ Xt, C.Adj t w ∧ w ∈ W) (hfree : ¬ cycleGraph 8 ⊑ G) :
    Xs.card - 2 ≤ (CN G W s t).card ∨ Xt.card - 2 ≤ (CN G W s t).card := by
  rcases sl_or G C hsc s t hst hn Xs Xt (fun w hw => (hXs w hw).1) (fun w hw => (hXt w hw).1) hfree with h | h
  · refine Or.inl (le_trans h (Finset.card_le_card fun w hw => ?_))
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    exact (mem_CN G).2 ⟨(hXs w h1).2, hsc.1 (hXs w h1).1, h2⟩
  · refine Or.inr (le_trans h (Finset.card_le_card fun w hw => ?_))
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    exact (mem_CN G).2 ⟨(hXt w h1).2, h2, hsc.1 (hXt w h1).1⟩

theorem class5 (hsc : SC G C) (u : Fin 7 → V) (hu : Function.Injective u) (W : Finset V) (hUW : ∀ i, u i ∉ W)
    (a45 : G.Adj (u 4) (u 5)) (a46 : G.Adj (u 4) (u 6)) (n04 : ¬ G.Adj (u 0) (u 4)) (n05 : ¬ G.Adj (u 0) (u 5))
    (n06 : ¬ G.Adj (u 0) (u 6)) (X0 X4 X5 X6 : Finset V) (hX0 : ∀ w ∈ X0, C.Adj (u 0) w ∧ w ∈ W)
    (hX4 : ∀ w ∈ X4, C.Adj (u 4) w ∧ w ∈ W) (hX5 : ∀ w ∈ X5, C.Adj (u 5) w ∧ w ∈ W)
    (hX6 : ∀ w ∈ X6, C.Adj (u 6) w ∧ w ∈ W) (c0 : 10 ≤ X0.card) (c4 : 8 ≤ X4.card) (c5 : 9 ≤ X5.card)
    (c6 : 9 ≤ X6.card) (N0 : Finset V) (hN0 : ∀ w, G.Adj (u 0) w → w ∈ N0) (cN0 : N0.card ≤ 10) :
    cycleGraph 8 ⊑ G := by
  by_contra hfree
  have ne : ∀ i j : Fin 7, i ≠ j → u i ≠ u j := fun i j h e => h (hu e)
  have R4 := sl_cn G C hsc W (u 0) (u 4) (ne 0 4 (by decide)) n04 X0 X4 hX0 hX4 hfree
  have R5 := sl_cn G C hsc W (u 0) (u 5) (ne 0 5 (by decide)) n05 X0 X5 hX0 hX5 hfree
  have R6 := sl_cn G C hsc W (u 0) (u 6) (ne 0 6 (by decide)) n06 X0 X6 hX0 hX6 hfree
  have r4 : 6 ≤ (CN G W (u 0) (u 4)).card := by omega
  have r5 : 7 ≤ (CN G W (u 0) (u 5)).card := by omega
  have r6 : 7 ≤ (CN G W (u 0) (u 6)).card := by omega
  have sub : ∀ t, CN G W (u 0) t ⊆ N0 := fun t w hw => hN0 w ((mem_CN G).1 hw).2.1
  have i45 : 3 ≤ (CN G W (u 0) (u 4) ∩ CN G W (u 0) (u 5)).card := by
    have := Finset.card_union_add_card_inter (CN G W (u 0) (u 4)) (CN G W (u 0) (u 5))
    have := Finset.card_le_card (Finset.union_subset (sub (u 4)) (sub (u 5)))
    omega
  have i46 : 3 ≤ (CN G W (u 0) (u 4) ∩ CN G W (u 0) (u 6)).card := by
    have := Finset.card_union_add_card_inter (CN G W (u 0) (u 4)) (CN G W (u 0) (u 6))
    have := Finset.card_le_card (Finset.union_subset (sub (u 4)) (sub (u 6)))
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < (CN G W (u 0) (u 4) ∩ CN G W (u 0) (u 5)).card)
  obtain ⟨d, hd, hdc⟩ := exists_ne1 (CN G W (u 0) (u 4) ∩ CN G W (u 0) (u 6)) (by omega) c
  obtain ⟨a, ha, hac, had⟩ := exists_ne2 (CN G W (u 0) (u 5)) (by omega) c d
  obtain ⟨b, hb, hba, hbc, hbd⟩ := exists_ne3 (CN G W (u 0) (u 6)) (by omega) a c d
  obtain ⟨hc4, hc5⟩ := Finset.mem_inter.1 hc
  obtain ⟨hd4, hd6⟩ := Finset.mem_inter.1 hd
  rw [mem_CN] at hc4 hc5 hd4 hd6 ha hb
  have nW : ∀ {w}, w ∈ W → ∀ i, w ≠ u i := fun hw i h => hUW i (h ▸ hw)
  refine hfree (c8_list G (u 0) a (u 5) c (u 4) d (u 6) b ?_ ha.2.1 ha.2.2.symm hc5.2.2 hc4.2.2.symm hd4.2.2
    hd6.2.2.symm hb.2.2 hb.2.1.symm)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  have := nW ha.1; have := nW hb.1; have := nW hc4.1; have := nW hd4.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    first
    | assumption
    | exact Ne.symm ‹_›
    | exact ne _ _ (by decide)
    | exact (nW ha.1 _).symm
    | exact (nW hb.1 _).symm
    | exact (nW hc4.1 _).symm
    | exact (nW hd4.1 _).symm
    | exact nW ha.1 _
    | exact nW hb.1 _
    | exact nW hc4.1 _
    | exact nW hd4.1 _

theorem class1 (hsc : SC G C) (u : Fin 7 → V) (hu : Function.Injective u) (W : Finset V) (hUW : ∀ i, u i ∉ W)
    (a01 : G.Adj (u 0) (u 1)) (a0 : ∀ i : Fin 7, i = 2 ∨ i = 3 ∨ i = 4 → G.Adj (u 0) (u i))
    (a1 : ∀ i : Fin 7, i = 2 ∨ i = 3 ∨ i = 4 → G.Adj (u 1) (u i)) (a56 : G.Adj (u 5) (u 6))
    (n23 : ¬ G.Adj (u 2) (u 3)) (n5 : ∀ i : Fin 7, i = 2 ∨ i = 3 ∨ i = 4 → ¬ G.Adj (u 5) (u i))
    (n6 : ∀ i : Fin 7, i = 2 ∨ i = 3 ∨ i = 4 → ¬ G.Adj (u 6) (u i))
    (X : Fin 7 → Finset V) (hX : ∀ i, ∀ w ∈ X i, C.Adj (u i) w ∧ w ∈ W)
    (c8 : ∀ i : Fin 7, i = 2 ∨ i = 3 ∨ i = 4 → 8 ≤ (X i).card) (c5 : 3 ≤ (X 5).card) (c6 : 3 ≤ (X 6).card) :
    cycleGraph 8 ⊑ G := by
  by_contra hfree
  have ne : ∀ i j : Fin 7, i ≠ j → u i ≠ u j := fun i j h e => h (hu e)
  have nW : ∀ {w}, w ∈ W → ∀ i, w ≠ u i := fun hw i h => hUW i (h ▸ hw)
  -- (α)
  have alpha : ∀ x y : Fin 7, (x = 2 ∨ x = 3 ∨ x = 4) → (y = 2 ∨ y = 3 ∨ y = 4) → x ≠ y →
      ∀ w ∈ CN G W (u 5) (u x), ∀ d ∈ CN G W (u 6) (u y), w = d := by
    intro x y hx hy hxy w hw d hd
    by_contra hwd
    rw [mem_CN] at hw hd
    apply hfree
    refine c8_list G (u 5) w (u x) (u 0) (u 1) (u y) d (u 6) ?_ hw.2.1 hw.2.2.symm (a0 x hx).symm a01 (a1 y hy)
      hd.2.2 hd.2.1.symm a56.symm
    have := nW hw.1; have := nW hd.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> (try exact absurd rfl hxy) <;>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    first
    | assumption
    | exact Ne.symm ‹_›
    | exact ne _ _ (by decide)
    | exact (nW hw.1 _).symm
    | exact (nW hd.1 _).symm
    | exact nW hw.1 _
    | exact nW hd.1 _
  -- non-emptiness of the CN sets via SL
  have nonE : ∀ t : Fin 7, (t = 5 ∨ t = 6) → ∀ x : Fin 7, (x = 2 ∨ x = 3 ∨ x = 4) →
      (CN G W (u t) (u x)).Nonempty := by
    intro t ht x hx
    have htx : u t ≠ u x := ne _ _ (by rcases ht with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> decide)
    have hn : ¬ G.Adj (u t) (u x) := by rcases ht with rfl | rfl; exact n5 x hx; exact n6 x hx
    have ct : 3 ≤ (X t).card := by rcases ht with rfl | rfl; exact c5; exact c6
    have := c8 x hx
    rcases sl_cn G C hsc W (u t) (u x) htx hn (X t) (X x) (hX t) (hX x) hfree with h | h <;>
      exact Finset.card_pos.1 (by omega)
  obtain ⟨z, hz⟩ := nonE 5 (by decide) 2 (by decide)
  obtain ⟨d3, hd3⟩ := nonE 6 (by decide) 3 (by decide)
  have z3 : z = d3 := alpha 2 3 (by decide) (by decide) (by decide) z hz d3 hd3
  have S2 : ∀ w ∈ CN G W (u 5) (u 2), w = z := fun w hw =>
    (alpha 2 3 (by decide) (by decide) (by decide) w hw d3 hd3).trans z3.symm
  have S4 : ∀ w ∈ CN G W (u 5) (u 4), w = z := fun w hw =>
    (alpha 4 3 (by decide) (by decide) (by decide) w hw d3 hd3).trans z3.symm
  obtain ⟨w2, hw2, hw2z⟩ := exists_ne1 (X 5) (by omega) z
  obtain ⟨cw2, w2W⟩ := hX 5 w2 hw2
  have w2n : ∀ i : Fin 7, (i = 2 ∨ i = 4) → ¬ G.Adj (u i) w2 := by
    intro i hi h
    rcases hi with rfl | rfl
    · exact hw2z (S2 w2 ((mem_CN G).2 ⟨w2W, hsc.1 cw2, h⟩))
    · exact hw2z (S4 w2 ((mem_CN G).2 ⟨w2W, hsc.1 cw2, h⟩))
  -- c ∈ N_W(u2) ∩ N_W(u3)
  have c2 := c8 2 (by decide); have c3 := c8 3 (by decide); have c4 := c8 4 (by decide)
  obtain ⟨c, hc⟩ : (CN G W (u 2) (u 3)).Nonempty := by
    rcases sl_cn G C hsc W (u 2) (u 3) (ne 2 3 (by decide)) n23 (X 2) (X 3) (hX 2) (hX 3) hfree with h | h <;>
      exact Finset.card_pos.1 (by omega)
  obtain ⟨a, ha, haz, hac⟩ := exists_ne2 (X 2) (by omega) z c
  obtain ⟨b, hb, hbz, hba, hbc⟩ := exists_ne3 (X 4) (by omega) z a c
  obtain ⟨ca, aW⟩ := hX 2 a ha
  obtain ⟨cb, bW⟩ := hX 4 b hb
  rw [mem_CN] at hc
  -- w2 sees a and b
  have wadj : ∀ i : Fin 7, (i = 2 ∨ i = 4) → ∀ e, C.Adj (u i) e → e ∈ W → e ≠ z →
      (∀ w ∈ CN G W (u 5) (u i), w = z) → G.Adj w2 e := by
    intro i hi e ce eW ez Si
    have h5i : ¬ G.Adj (u 5) (u i) := n5 i (by rcases hi with rfl | rfl <;> simp)
    rcases hsc.2 (u 5) w2 (u i) e cw2 ce with h | h | h | h | h | h | h | h
    · exact absurd h (ne _ _ (by rcases hi with rfl | rfl <;> decide))
    · exact absurd (h ▸ eW) (hUW 5)
    · exact absurd (h ▸ w2W) (hUW i)
    · exact absurd (h ▸ hsc.1 ce) (w2n i hi)
    · exact absurd h h5i
    · exact absurd (Si e ((mem_CN G).2 ⟨eW, h, hsc.1 ce⟩)) ez
    · exact absurd h.symm (w2n i hi)
    · exact h
  have wa := wadj 2 (Or.inl rfl) a ca aW haz S2
  have wb := wadj 4 (Or.inr rfl) b cb bW hbz S4
  have w2a : w2 ≠ a := fun h => w2n 2 (Or.inl rfl) (h ▸ hsc.1 ca)
  have w2b : w2 ≠ b := fun h => w2n 4 (Or.inr rfl) (h ▸ hsc.1 cb)
  have w2c : w2 ≠ c := fun h => w2n 2 (Or.inl rfl) (h ▸ hc.2.1)
  apply hfree
  refine c8_list G w2 a (u 2) c (u 3) (u 0) (u 4) b ?_ wa (hsc.1 ca).symm hc.2.1 hc.2.2.symm
    (a0 3 (by decide)).symm (a0 4 (by decide)) (hsc.1 cb) wb.symm
  have := nW aW; have := nW bW; have := nW hc.1; have := nW w2W
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
  first
  | assumption
  | exact Ne.symm ‹_›
  | exact ne _ _ (by decide)
  | exact (nW aW _).symm
  | exact (nW bW _).symm
  | exact (nW hc.1 _).symm
  | exact (nW w2W _).symm
  | exact nW aW _
  | exact nW bW _
  | exact nW hc.1 _
  | exact nW w2W _

end K4D10M
end

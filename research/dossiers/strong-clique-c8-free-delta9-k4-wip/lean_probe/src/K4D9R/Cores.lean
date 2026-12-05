module

public import K4D9Q.Cores
public import K4D9Q.QC.C5_0
public import K4D9Q.QC.C5_1
public import K4D9Q.QC.C5_2
public import K4D9Q.QC.C5_3
public import K4D9Q.QC.C5_4
public import K4D9Q.QC.C5_5
public import K4D9Q.QC.C5_6
public import K4D9Q.QC.C5_7
public import K4D9Q.QC.C5_8
public import K4D9Q.QC.C5_9
public import K4D9Q.QC.C5_10
public import K4D9Q.QC.C5_11
public import K4D9Q.QC.C5_12
public import K4D9Q.QC.C6_0
public import K4D9Q.QC.C6_1
public import K4D9Q.QC.C6_2
public import K4D9Q.QC.C6_3
public import K4D9Q.QC.C6_4
public import K4D9Q.QC.C6_5
public import K4D9Q.QC.C6_6
public import K4D9Q.QC.C6_7
public import K4D9Q.QC.C6_8

/-! K4D9R.Cores — the QH certificates of the core lists C5 (A = 5) and C56 = C5 ++ C6 (A = 6) in `good_close` form
(native, Neon review pending). -/

@[expose] public section
namespace K4D9R
open K4D9C K4D9P K4D9Q

theorem qhCert_mono {q : Nat} {cq : List (Nat × Nat)} {pw : List (List Nat)} {Lf : List Nat} {A A' : Nat}
    (h : qhCert q cq pw Lf A = true) (hA : A ≤ A') : qhCert q cq pw Lf A' = true := by
  unfold qhCert at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, fun S hS => le_trans (h.2 S hS) hA⟩

theorem certC5 : ∀ c < C5.length, ∃ pw Lf, qhCert (C5.getD c (0, [])).1 (C5.getD c (0, [])).2 pw Lf 5 = true := by
  intro c hc
  have hl : C5.length = 13 := by decide +kernel
  by_cases h0 : c = 0
  · subst h0; exact ⟨_, _, K4D9Q.QC.C5_0.cert⟩
  by_cases h1 : c = 1
  · subst h1; exact ⟨_, _, K4D9Q.QC.C5_1.cert⟩
  by_cases h2 : c = 2
  · subst h2; exact ⟨_, _, K4D9Q.QC.C5_2.cert⟩
  by_cases h3 : c = 3
  · subst h3; exact ⟨_, _, K4D9Q.QC.C5_3.cert⟩
  by_cases h4 : c = 4
  · subst h4; exact ⟨_, _, K4D9Q.QC.C5_4.cert⟩
  by_cases h5 : c = 5
  · subst h5; exact ⟨_, _, K4D9Q.QC.C5_5.cert⟩
  by_cases h6 : c = 6
  · subst h6; exact ⟨_, _, K4D9Q.QC.C5_6.cert⟩
  by_cases h7 : c = 7
  · subst h7; exact ⟨_, _, K4D9Q.QC.C5_7.cert⟩
  by_cases h8 : c = 8
  · subst h8; exact ⟨_, _, K4D9Q.QC.C5_8.cert⟩
  by_cases h9 : c = 9
  · subst h9; exact ⟨_, _, K4D9Q.QC.C5_9.cert⟩
  by_cases h10 : c = 10
  · subst h10; exact ⟨_, _, K4D9Q.QC.C5_10.cert⟩
  by_cases h11 : c = 11
  · subst h11; exact ⟨_, _, K4D9Q.QC.C5_11.cert⟩
  by_cases h12 : c = 12
  · subst h12; exact ⟨_, _, K4D9Q.QC.C5_12.cert⟩
  omega

theorem certC56 : ∀ c < C56.length, ∃ pw Lf, qhCert (C56.getD c (0, [])).1 (C56.getD c (0, [])).2 pw Lf 6 = true := by
  intro c hc
  have hl : C56.length = 22 := by decide +kernel
  by_cases h0 : c = 0
  · subst h0; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_0.cert (by decide)⟩
  by_cases h1 : c = 1
  · subst h1; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_1.cert (by decide)⟩
  by_cases h2 : c = 2
  · subst h2; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_2.cert (by decide)⟩
  by_cases h3 : c = 3
  · subst h3; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_3.cert (by decide)⟩
  by_cases h4 : c = 4
  · subst h4; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_4.cert (by decide)⟩
  by_cases h5 : c = 5
  · subst h5; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_5.cert (by decide)⟩
  by_cases h6 : c = 6
  · subst h6; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_6.cert (by decide)⟩
  by_cases h7 : c = 7
  · subst h7; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_7.cert (by decide)⟩
  by_cases h8 : c = 8
  · subst h8; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_8.cert (by decide)⟩
  by_cases h9 : c = 9
  · subst h9; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_9.cert (by decide)⟩
  by_cases h10 : c = 10
  · subst h10; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_10.cert (by decide)⟩
  by_cases h11 : c = 11
  · subst h11; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_11.cert (by decide)⟩
  by_cases h12 : c = 12
  · subst h12; exact ⟨_, _, qhCert_mono K4D9Q.QC.C5_12.cert (by decide)⟩
  by_cases h13 : c = 13
  · subst h13; exact ⟨_, _, K4D9Q.QC.C6_0.cert⟩
  by_cases h14 : c = 14
  · subst h14; exact ⟨_, _, K4D9Q.QC.C6_1.cert⟩
  by_cases h15 : c = 15
  · subst h15; exact ⟨_, _, K4D9Q.QC.C6_2.cert⟩
  by_cases h16 : c = 16
  · subst h16; exact ⟨_, _, K4D9Q.QC.C6_3.cert⟩
  by_cases h17 : c = 17
  · subst h17; exact ⟨_, _, K4D9Q.QC.C6_4.cert⟩
  by_cases h18 : c = 18
  · subst h18; exact ⟨_, _, K4D9Q.QC.C6_5.cert⟩
  by_cases h19 : c = 19
  · subst h19; exact ⟨_, _, K4D9Q.QC.C6_6.cert⟩
  by_cases h20 : c = 20
  · subst h20; exact ⟨_, _, K4D9Q.QC.C6_7.cert⟩
  by_cases h21 : c = 21
  · subst h21; exact ⟨_, _, K4D9Q.QC.C6_8.cert⟩
  omega

theorem ltC5 : ∀ c < C5.length, ∀ p ∈ (C5.getD c (0, [])).2, p.1 < (C5.getD c (0, [])).1 ∧ p.2 < (C5.getD c (0, [])).1 := by
  decide +kernel

theorem ltC56 : ∀ c < C56.length, ∀ p ∈ (C56.getD c (0, [])).2, p.1 < (C56.getD c (0, [])).1 ∧ p.2 < (C56.getD c (0, [])).1 := by
  decide +kernel

end K4D9R
end

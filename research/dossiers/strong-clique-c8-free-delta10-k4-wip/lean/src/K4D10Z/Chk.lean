module

public import K4D10Z.Sound

/-!
K4D10Z.Chk — the certificate tree, its checker `chk`, and `chk_sound` (core Lean; native, Neon review pending).
See K4D10Z.Sound for the leaf semantics.
-/

@[expose] public section
namespace K4D10Z
open K4D10S.CS

def degg (g : Nat → Nat → Bool) (v : Nat) : Nat := ((List.range 9).filter (fun w => g v w)).length
def degsum (g : Nat → Nat → Bool) : Nat := ((List.range 9).map (degg g)).sum
def Dn (F v : Nat) : Nat := ((List.range 9).filter (fun w => w != v && !has F v w)).length
def cntA (A j : Nat) : Nat := ((List.range 9).filter (fun w => has A j w)).length
def Dp (ge : List (Nat × Nat)) (F j : Nat) : Nat :=
  ge.foldr (fun p m => if p.2 = j then min m (Dn F p.1) else m) (Dn F j)
def sumD (ge : List (Nat × Nat)) (F : Nat) : Nat := ((List.range 9).map (Dp ge F)).sum

def full (A F : Nat) : Bool :=
  (List.range 9).all (fun x => (List.range 9).all (fun y =>
    (x == y && !has A x y) || (x != y && (has A x y || has F x y))))

structure Hyps (g : Nat → Nat → Bool) (ge Pp Pm : List (Nat × Nat)) : Prop where
  symm : ∀ a b, g a b = g b a
  loop : ∀ a, g a a = false
  free : C8free 9 g
  hge : ∀ p ∈ ge, p.1 < 9 ∧ p.2 < 9 ∧ degg g p.2 ≤ degg g p.1
  hsum : 40 ≤ degsum g
  hPp : ∀ p ∈ Pp, g p.1 p.2 = true
  hPm : ∀ p ∈ Pm, g p.1 p.2 = false

def QHres (g : Nat → Nat → Bool) : Prop :=
  ∃ a, 6 * a + degsum g ≤ 92 ∧ (∀ S, S < 512 → FreeS g S → popc S ≤ a) ∧ ∀ S T, AdmS g S T → False

def Res (g : Nat → Nat → Bool) (survs : List Nat) : Prop :=
  QHres g ∨ ∃ k, k < survs.length ∧ ∀ x y, x < 9 → y < 9 → g x y = has (survs.getD k 0) x y

def ExtOK (Pr : Nat → Nat → Prop) : List (Nat × Nat) → Prop
  | [] => True
  | p :: t => Pr p.1 p.2 ∧ ExtOK Pr t

theorem extOK_mem {Pr : Nat → Nat → Prop} : ∀ {l : List (Nat × Nat)}, ExtOK Pr l → ∀ {A F : Nat}, l.contains (A, F) = true →
    Pr A F
  | [], _, _, _, h => by simp at h
  | p :: t, h, A, F, hc => by
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with hc | hc
    · subst hc; exact h.1
    · exact extOK_mem h.2 (by simpa using hc)

inductive T
  | forb (c : List Nat) (t : T)
  | inc (a b : Nat) (t : T)
  | exc (a b : Nat) (t : T)
  | split (a b : Nat) (t1 t2 : T)
  | sum
  | deg (i j : Nat)
  | qh (R7 R6 : List Nat) (w7 w6 : List (List Nat)) (a : Nat)
  | surv (k : Nat)
  | ext

def chk (ge Pp Pm : List (Nat × Nat)) (survs : List Nat) (exts : List (Nat × Nat)) : T → Nat → Nat → Bool
  | .forb c t, A, F => witOK 9 A c && chk ge Pp Pm survs exts t A (add F (c.getD 0 0) (c.getD 1 0))
  | .inc a b t, A, F => Pp.contains (a, b) && decide (a < 9) && decide (b < 9) &&
      chk ge Pp Pm survs exts t (add A a b) F
  | .exc a b t, A, F => Pm.contains (a, b) && decide (a < 9) && decide (b < 9) &&
      chk ge Pp Pm survs exts t A (add F a b)
  | .split a b t1 t2, A, F => decide (a < 9) && decide (b < 9) && chk ge Pp Pm survs exts t1 (add A a b) F &&
      chk ge Pp Pm survs exts t2 A (add F a b)
  | .sum, _, F => decide (sumD ge F < 40)
  | .deg i j, A, F => ge.contains (i, j) && decide (Dn F i < cntA A j)
  | .qh R7 R6 w7 w6 a, A, F => R7 == masks w7 && R6 == masks w6 && w7.all (pathOK A 7) && w6.all (pathOK A 6) &&
      noself R7 && noself R6 && abound R7 a && decide (6 * a + sumD ge F ≤ 92) && nd A R7 R6 (fun _ _ => false) 9 0 0 0 0
  | .surv k, A, F => decide (k < survs.length) && A == survs.getD k 0 && full A F
  | .ext, A, F => exts.contains (A, F)

/-! ### counting lemmas -/

theorem filter_len_mono (l : List Nat) (p q : Nat → Bool) (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    cases hp : p x <;> cases hq : q x <;> simp_all [List.filter_cons] <;> omega

theorem sum_map_mono (l : List Nat) (f h : Nat → Nat) (hl : ∀ x ∈ l, f x ≤ h x) : (l.map f).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hl x (List.mem_cons_self ..)) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem degg_le_Dn {g : Nat → Nat → Bool} {A F : Nat} (hI : Inv g A F) (hloop : ∀ a, g a a = false) {v : Nat}
    (hv : v < 9) : degg g v ≤ Dn F v := by
  unfold degg Dn
  apply filter_len_mono
  intro w hw hg
  have hw9 := List.mem_range.1 hw
  have hne : (w != v) = true := by
    cases e : (w != v) with
    | true => rfl
    | false =>
      have : w = v := by simpa using e
      subst this; rw [hloop] at hg; exact absurd hg (by decide)
  have hF : has F v w = false := by
    cases e : has F v w with
    | false => rfl
    | true => have := (hI v w (by omega) (by omega)).2 e; rw [this] at hg; exact absurd hg (by decide)
  simp [hne, hF]

theorem cnt_le_degg {g : Nat → Nat → Bool} {A F : Nat} (hI : Inv g A F) {j : Nat} (hj : j < 9) :
    cntA A j ≤ degg g j := by
  unfold cntA degg
  apply filter_len_mono
  intro w hw h
  exact (hI j w (by omega) (by have := List.mem_range.1 hw; omega)).1 h

theorem degg_le_Dp {g : Nat → Nat → Bool} {A F : Nat} {ge : List (Nat × Nat)} (hI : Inv g A F)
    (hloop : ∀ a, g a a = false) (hge : ∀ p ∈ ge, p.1 < 9 ∧ p.2 < 9 ∧ degg g p.2 ≤ degg g p.1) {j : Nat}
    (hj : j < 9) : degg g j ≤ Dp ge F j := by
  unfold Dp
  induction ge with
  | nil => exact degg_le_Dn hI hloop hj
  | cons p t ih =>
    simp only [List.foldr_cons]
    have ih' := ih (fun q hq => hge q (List.mem_cons_of_mem _ hq))
    have hp := hge p (List.mem_cons_self ..)
    by_cases e : p.2 = j
    · rw [if_pos e]
      refine Nat.le_min.2 ⟨ih', ?_⟩
      have := degg_le_Dn hI hloop hp.1
      rw [← e]; omega
    · rw [if_neg e]; exact ih'

theorem degsum_le {g : Nat → Nat → Bool} {A F : Nat} {ge : List (Nat × Nat)} (hI : Inv g A F)
    (hloop : ∀ a, g a a = false) (hge : ∀ p ∈ ge, p.1 < 9 ∧ p.2 < 9 ∧ degg g p.2 ≤ degg g p.1) :
    degsum g ≤ sumD ge F :=
  sum_map_mono _ _ _ fun j hj => degg_le_Dp hI hloop hge (List.mem_range.1 hj)

/-! ### soundness -/

theorem inv_addA {g : Nat → Nat → Bool} (hsym : ∀ a b, g a b = g b a) {A F a b : Nat} (ha : a < 16) (hb : b < 16)
    (hg : g a b = true) (hI : Inv g A F) : Inv g (add A a b) F := by
  intro x y hx hy
  refine ⟨?_, (hI x y hx hy).2⟩
  intro hA
  rcases (has_add ha hb hx hy).1 hA with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hI x y hx hy).1 h
  · exact hg
  · rw [hsym]; exact hg

theorem inv_addF {g : Nat → Nat → Bool} (hsym : ∀ a b, g a b = g b a) {A F a b : Nat} (ha : a < 16) (hb : b < 16)
    (hg : g a b = false) (hI : Inv g A F) : Inv g A (add F a b) := by
  intro x y hx hy
  refine ⟨(hI x y hx hy).1, ?_⟩
  intro hF
  rcases (has_add ha hb hx hy).1 hF with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hI x y hx hy).2 h
  · exact hg
  · rw [hsym]; exact hg

theorem forb_ne {g : Nat → Nat → Bool} {A F : Nat} (hfree : C8free 9 g) (hI : Inv g A F) (c : List Nat)
    (hw : witOK 9 A c = true) : g (c.getD 0 0) (c.getD 1 0) = false ∧ c.getD 0 0 < 16 ∧ c.getD 1 0 < 16 := by
  simp only [witOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hw
  obtain ⟨⟨⟨hl, hnd⟩, hlt⟩, hpath⟩ := hw
  have hv : ∀ i, c.getD i 0 < 16 := fun i => Nat.lt_of_lt_of_le (getD_lt hlt (by decide) i) (by decide)
  refine ⟨?_, hv 0, hv 1⟩
  cases hg : g (c.getD 0 0) (c.getD 1 0) with
  | false => rfl
  | true =>
    exfalso
    refine hfree c hl hnd hlt ?_
    intro i hi
    match i, hi with
    | 0, _ => simpa using hg
    | k + 1, hk =>
      have := hpath k (by omega)
      exact (hI _ _ (hv _) (hv _)).1 this

theorem chk_sound (ge Pp Pm : List (Nat × Nat)) (survs : List Nat) (exts : List (Nat × Nat)) (g : Nat → Nat → Bool)
    (hH : Hyps g ge Pp Pm)
    (hext : ExtOK (fun A F => Inv g A F → Res g survs) exts) :
    ∀ (t : T) (A F : Nat), Inv g A F → chk ge Pp Pm survs exts t A F = true → Res g survs := by
  intro t
  induction t with
  | forb c t ih =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨hw, ht⟩ := h
    obtain ⟨hne, h0, h1⟩ := forb_ne hH.free hI c hw
    exact ih A _ (inv_addF hH.symm h0 h1 hne hI) ht
  | inc a b t ih =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc, ha⟩, hb⟩, ht⟩ := h
    have hg : g a b = true := hH.hPp (a, b) (by simpa using hc)
    exact ih _ F (inv_addA hH.symm (by omega) (by omega) hg hI) ht
  | exc a b t ih =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc, ha⟩, hb⟩, ht⟩ := h
    have hg : g a b = false := hH.hPm (a, b) (by simpa using hc)
    exact ih A _ (inv_addF hH.symm (by omega) (by omega) hg hI) ht
  | split a b t1 t2 ih1 ih2 =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩ := h
    cases hg : g a b with
    | true => exact ih1 _ F (inv_addA hH.symm (by omega) (by omega) hg hI) h1
    | false => exact ih2 A _ (inv_addF hH.symm (by omega) (by omega) hg hI) h2
  | sum =>
    intro A F hI h
    simp only [chk, decide_eq_true_eq] at h
    have := degsum_le hI hH.loop hH.hge
    have := hH.hsum
    omega
  | deg i j =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hc, hlt⟩ := h
    have hp := hH.hge (i, j) (by simpa using hc)
    have h1 := degg_le_Dn hI hH.loop hp.1
    have h2 := cnt_le_degg hI hp.2.1
    have h3 := hp.2.2
    simp only at h1 h2 h3
    omega
  | qh R7 R6 w7 w6 a =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨e7, e6⟩, hw7⟩, hw6⟩, hn7⟩, hn6⟩, hab⟩, hsum⟩, hnd⟩ := h
    have hR7 : Rsound R7 g 7 := e7 ▸ masks_sound w7 hI hw7
    have hR6 : Rsound R6 g 6 := e6 ▸ masks_sound w6 hI hw6
    left
    refine ⟨a, ?_, abound_sound hR7 hn7 hab, ?_⟩
    · have := degsum_le hI hH.loop hH.hge; omega
    · intro S T hadm
      have := adm_fin hI hR7 hR6 hn7 hn6 hnd S T hadm
      exact absurd this (by decide)
  | surv k =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hk, hA⟩, hf⟩ := h
    right
    refine ⟨k, hk, fun x y hx hy => ?_⟩
    rw [← hA]
    have hxy := (List.all_eq_true.1 ((List.all_eq_true.1 hf) x (List.mem_range.2 hx))) y (List.mem_range.2 hy)
    have hI' := hI x y (by omega) (by omega)
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Bool.true_and, bne_self_eq_false, Bool.false_and, Bool.or_false,
        Bool.not_eq_true'] at hxy
      rw [hxy, hH.loop]
    · have e' : (x == y) = false := by simpa using e
      have e'' : (x != y) = true := by simpa using e
      rw [e', e''] at hxy
      simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_eq_true] at hxy
      cases hA' : has A x y with
      | true => exact hI'.1 hA'
      | false =>
        rcases hxy with h | h
        · rw [hA'] at h; exact absurd h (by decide)
        · exact hI'.2 h
  | ext =>
    intro A F hI h
    simp only [chk] at h
    exact extOK_mem hext h hI

/-- top form: a passing tree from the empty state -/
theorem res_of_chk (ge Pp Pm : List (Nat × Nat)) (survs : List Nat) (exts : List (Nat × Nat)) (t : T) (A F : Nat)
    (hchk : chk ge Pp Pm survs exts t A F = true) (g : Nat → Nat → Bool) (hH : Hyps g ge Pp Pm)
    (hext : ExtOK (fun A F => Inv g A F → Res g survs) exts) (hI : Inv g A F) : Res g survs :=
  chk_sound ge Pp Pm survs exts g hH hext t A F hI hchk

theorem inv_zero (g : Nat → Nat → Bool) : Inv g 0 0 := fun x y _ _ => by simp [has_zero]

end K4D10Z
end

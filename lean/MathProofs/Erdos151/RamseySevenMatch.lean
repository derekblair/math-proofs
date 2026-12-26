import MathProofs.Erdos151.RamseyCountMatch

/-! Reduction of (7,19,37) to groups of profiles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

/-- The unique extra incidence is at mark i. -/
def Cnt.seven (i : Fin 6) : List ℕ :=
  (List.finRange 6).map fun a => if a = i then 7 else 6

theorem Cnt.seven_get : ∀ i a, Vec.get (Cnt.seven i) a = if a = i then 7 else 6 := by decide +kernel

theorem Cnt.rows_seven (long : ∀ a, 6 ≤ (row L a).card) (hs : (∑ x, (L x).card) = 37) :
    ∃ i, ∀ a, (row L a).card = Vec.get (Cnt.seven i) a := by
  have e := Frozen.sum_rows L
  rw [hs] at e
  obtain ⟨i, hi⟩ : ∃ i, 6 < (row L i).card := by
    by_contra! h
    have hle := sum_le_sum (s := univ) (fun a _ => h a)
    rw [e, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  refine ⟨i, fun a => ?_⟩
  have eq : (∑ b : Fin 6, if b = i then 7 else 6) = 37 := by
    clear hi
    fin_cases i <;> decide
  have le (b : Fin 6) : (if b = i then 7 else 6) ≤ (row L b).card := by
    split
    · subst b; exact hi
    · exact long b
  rw [Cnt.seven_get]
  exact ((Finset.sum_eq_sum_iff_of_le (fun b _ => le b)).mp (eq.trans e.symm) a (mem_univ a)).symm

/-- One quadruple or two triples, including equal triples. -/
def Cnt.ExcessTwo (ts : List ℕ) : Prop :=
  (∃ c : Finset (Fin 6), c.card = 4 ∧ ts = [Finset.mask c]) ∨
  (∃ c d : Finset (Fin 6), c.card = 3 ∧ d.card = 3 ∧ ts = [Finset.mask c, Finset.mask d])

set_option maxHeartbeats 800000 in
theorem Cnt.excess_two (hb : (blank L).card = 7) (ho : (once L).card = 19)
    (hs : (∑ x, (L x).card) = 37) :
    ∃ ts, Cnt.ExcessTwo ts ∧ Cnt.LargeCounts L ts := by
  let S := (multi L).filter fun x => 3 ≤ (L x).card
  have big (x) (hx : x ∈ S) : 3 ≤ (L x).card := (mem_filter.mp hx).2
  have hsum : ∑ x ∈ S, ((L x).card - 2) = 2 := by
    have h : (∑ x ∈ multi L, (L x).card) = 2 * (multi L).card + ∑ x ∈ S, ((L x).card - 2) := by
      unfold S
      rw [sum_filter, Frozen.sum_two, ← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      have := mem_multi.mp hx
      split <;> omega
    have := Frozen.sum_labels L
    have := Frozen.card_multi L
    omega
  have hcls (c : Finset (Fin 6)) (hc : 3 ≤ c.card) : cls L c = S.filter fun x => L x = c := by
    ext x
    simp only [mem_cls, mem_filter, S, mem_multi]
    grind
  have hle : S.card ≤ 2 := by
    have h := sum_le_sum (s := S) (f := fun _ => 1) (g := fun x => (L x).card - 2)
      (fun x hx => by have := big x hx; omega)
    simpa [hsum] using h
  have hn : S.card ≠ 0 := by
    intro he
    rw [card_eq_zero.mp he, sum_empty] at hsum
    omega
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with h | h
  · obtain ⟨x, hx⟩ := card_eq_one.mp h
    rw [hx, sum_singleton] at hsum
    refine ⟨[Finset.mask (L x)], Or.inl ⟨L x, by omega, rfl⟩, fun c hc => ?_⟩
    rw [hcls c hc, hx, card_eq_sum_ones, sum_filter, sum_singleton]
    by_cases he : L x = c
    · simp [he]
    · simp [he, show Finset.mask (L x) ≠ Finset.mask c from fun e => he (Finset.mask_inj e)]
  · obtain ⟨x, y, hxy, he⟩ := card_eq_two.mp h
    have bx := big x (by simp [he])
    have by' := big y (by simp [he])
    rw [he, sum_pair hxy] at hsum
    refine ⟨[Finset.mask (L x), Finset.mask (L y)], Or.inr ⟨L x, L y, by omega, by omega, rfl⟩, fun c hc => ?_⟩
    rw [hcls c hc, he, card_eq_sum_ones, sum_filter, sum_pair hxy]
    have inj (z : Fin 34) : Finset.mask (L z) = Finset.mask c ↔ L z = c := ⟨Finset.mask_inj, congrArg _⟩
    simp [List.count_cons, inj, add_comm]

/-- The finite coverage obligation for the fourth count triple. -/
def Cnt.Covered37 : Prop :=
  ∀ v ∈ Vec.sorted 19, ∀ i ts, Cnt.ExcessTwo ts → Cnt.Group 262 7 (Cnt.seven i) v ts

theorem Cnt.Covered37.no_labeling (h : Cnt.Covered37)
    (ok : layerTest 9 6 30 118 134 X L false = true) (hm : (∑ i, (X i).card) ≤ 262)
    (long : ∀ a, 6 ≤ (row L a).card) (hb : (blank L).card = 7) (ho : (once L).card = 19)
    (hs : (∑ x, (L x).card) = 37) : False := by
  obtain ⟨σ, v, hv, hg⟩ := Frozen.sorted_groups (fun a => (group L a).card)
    (of_layer (residual_of_layer ok) ok).private_cap
  rw [← Frozen.private_total, ho] at hv
  let M := relabel L σ.symm
  have hb' : (blank M).card = 7 := (congrArg Finset.card (blank_relabel L σ.symm)).trans hb
  have ho' : (once M).card = 19 := by unfold M; rw [once_relabel, ho]
  have hs' : (∑ x, (M x).card) = 37 := (sum_card_relabel L σ.symm).trans hs
  obtain ⟨i, hi⟩ := Cnt.rows_seven (L := M) (fun a => by unfold M; rw [row_relabel]; apply long) hs'
  obtain ⟨ts, he, ht⟩ := Cnt.excess_two hb' ho' hs'
  refine (h v hv i ts he).no_labeling_seven (layerTest_relabel L false σ.symm ok) hm hb'
    (fun a => by change (group (relabel L σ.symm) a).card = _; rw [group_relabel, Equiv.symm_symm]; exact hg a) hi ?_ ht ?_ ?_
  · intro b hmem
    rcases he with ⟨c, hc, rfl⟩ | ⟨c, d, hc, hd, rfl⟩
    · exact ⟨c, by omega, (List.mem_singleton.mp hmem).symm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨c, by omega, rfl⟩
      · exact ⟨d, by omega, rfl⟩
  · intro a
    have ha := Cnt.seven_get i a
    unfold Vec.get at ha
    split at ha <;> omega
  · intro a b hab
    change Vec.get _ a ≤ 6 ∨ Vec.get _ b ≤ 6
    rw [Cnt.seven_get, Cnt.seven_get]
    split_ifs <;> omega

end Erdos151

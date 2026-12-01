import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

open scoped BigOperators
set_option linter.unusedSectionVars false
namespace HubEmbedding

structure IsTournament {V : Type*} (a : V → V → Prop) : Prop where
  loopless : ∀ v, ¬ a v v
  orient : ∀ {v w}, v ≠ w → (a v w ↔ ¬ a w v)

variable {V : Type*} [DecidableEq V] (a : V → V → Prop) [DecidableRel a]

def inScore (s : Finset V) (v : V) : ℕ := (s.filter fun w => a w v).card

theorem twice_scoreSum (ha : IsTournament a) (s : Finset V) :
    2 * (∑ v ∈ s, inScore a s v) = s.card * (s.card - 1) := by
  simp only [inScore, Finset.card_filter]
  rw [two_mul]
  calc
    (∑ v ∈ s, ∑ w ∈ s, if a w v then 1 else 0) +
        (∑ v ∈ s, ∑ w ∈ s, if a w v then 1 else 0) =
        ∑ v ∈ s, ∑ w ∈ s, ((if a w v then 1 else 0) +
          (if a v w then 1 else 0)) := by
      have hs : (∑ v ∈ s, ∑ w ∈ s, if a w v then (1 : ℕ) else 0) =
          ∑ v ∈ s, ∑ w ∈ s, if a v w then (1 : ℕ) else 0 := Finset.sum_comm
      calc
        _ = (∑ v ∈ s, ∑ w ∈ s, if a w v then 1 else 0) +
            (∑ v ∈ s, ∑ w ∈ s, if a v w then 1 else 0) :=
          congrArg (fun x => (∑ v ∈ s, ∑ w ∈ s, if a w v then (1 : ℕ) else 0) + x) hs
        _ = _ := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro v hv
          rw [← Finset.sum_add_distrib]
    _ = s.card * (s.card - 1) := by
      apply Finset.sum_const_nat
      intro v hv
      calc
        (∑ w ∈ s, ((if a w v then 1 else 0) + (if a v w then 1 else 0))) =
            ∑ w ∈ s, if w ≠ v then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro w hw
          by_cases h : w = v
          · subst w
            simp [ha.loopless]
          · by_cases h' : a w v
            · simp [h, h', (ha.orient h).mp h']
            · simp [h, h', (ha.orient (Ne.symm h)).mpr h']
        _ = s.card - 1 := by
          rw [← Finset.card_filter, Finset.filter_ne', Finset.card_erase_of_mem hv]

theorem card_le_of_scores_le (ha : IsTournament a) (s : Finset V) (k : ℕ)
    (h : ∀ v ∈ s, inScore a s v ≤ k) : s.card ≤ 2 * k + 1 := by
  by_cases hs : s.card = 0
  · omega
  have hsum : (∑ v ∈ s, inScore a s v) ≤ s.card * k := by
    calc
      _ ≤ ∑ v ∈ s, k := Finset.sum_le_sum h
      _ = _ := by simp
  have hh : s.card * (s.card - 1) ≤ s.card * (2 * k) := by
    rw [← twice_scoreSum a ha s]
    calc
      _ ≤ 2 * (s.card * k) := Nat.mul_le_mul_left 2 hsum
      _ = _ := by ring
  have hk := Nat.le_of_mul_le_mul_left hh (by omega)
  omega

theorem inScore_mono {s t : Finset V} (h : s ⊆ t) (v : V) :
    inScore a s v ≤ inScore a t v := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hws, ha⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨h hws, ha⟩

theorem IsTournament.reverse (ha : IsTournament a) :
    IsTournament (fun v w => a w v) := by
  exact ⟨ha.loopless, fun h => ha.orient (Ne.symm h)⟩

theorem mixed_center [Fintype V] (ha : IsTournament a) {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (hm : 2 * (d+r) - 1 ≤ Fintype.card V) :
    ∃ p : V, d ≤ inScore a Finset.univ p ∧
      r ≤ inScore (fun v w => a w v) Finset.univ p := by
  let P (v : V) := d ≤ inScore a Finset.univ v
  let H := Finset.univ.filter fun v => ¬ P v
  let L := Finset.univ.filter P
  have hH : H.card ≤ 2 * (d-1) + 1 := by
    apply card_le_of_scores_le a ha
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    have hb := inScore_mono a (Finset.subset_univ H) v
    change ¬ d ≤ inScore a Finset.univ v at hv'
    omega
  have hsum : L.card + H.card = Fintype.card V := by
    simpa only [L, H, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) P)
  have hL : 2*r ≤ L.card := by omega
  by_contra! hn
  have hb : L.card ≤ 2 * (r-1) + 1 := by
    apply card_le_of_scores_le (fun v w => a w v) (ha.reverse a)
    intro v hv
    have hv' : P v := (Finset.mem_filter.mp hv).2
    have hv'' := hn v hv'
    have hm' := inScore_mono (fun v w => a w v) (Finset.subset_univ L) v
    omega
  omega

def MixedStarArc {d r : ℕ} :
    Option (Fin d ⊕ Fin r) → Option (Fin d ⊕ Fin r) → Prop
  | some (.inl _), none => True
  | none, some (.inr _) => True
  | _, _ => False

theorem IsTournament.noReverse (ha : IsTournament a) {v w : V} (h : a v w) :
    ¬ a w v := by
  by_cases e : v = w
  · subst w
    exact ha.loopless v
  · exact (ha.orient e).mp h

/-- The outward and inward leaves of a mixed star both have positive cardinality. -/
theorem mixed_star_embeds [Fintype V] (ha : IsTournament a) {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (hm : 2 * (d+r) - 1 ≤ Fintype.card V) :
    ∃ f : Option (Fin d ⊕ Fin r) ↪ V,
      ∀ {u v}, MixedStarArc u v → a (f u) (f v) := by
  obtain ⟨p, hpL, hpR⟩ := mixed_center a ha hd hr hm
  let L := Finset.univ.filter (fun w => a w p)
  let R := Finset.univ.filter (fun w => a p w)
  obtain ⟨fL⟩ : Nonempty (Fin d ↪ L) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hpL
  obtain ⟨fR⟩ : Nonempty (Fin r ↪ R) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hpR
  have hL (i : Fin d) : a (fL i).1 p := (Finset.mem_filter.mp (fL i).2).2
  have hR (j : Fin r) : a p (fR j).1 := (Finset.mem_filter.mp (fR j).2).2
  let f : Option (Fin d ⊕ Fin r) → V
    | none => p
    | some (.inl i) => (fL i).1
    | some (.inr j) => (fR j).1
  have nL (i : Fin d) : (fL i).1 ≠ p := by
    intro h
    exact ha.loopless p (h ▸ hL i)
  have nR (j : Fin r) : (fR j).1 ≠ p := by
    intro h
    exact ha.loopless p (h ▸ hR j)
  have nLR (i : Fin d) (j : Fin r) : (fL i).1 ≠ (fR j).1 := by
    intro h
    exact IsTournament.noReverse a ha (hL i) (h.symm ▸ hR j)
  have hf : Function.Injective f := by
    intro u v huv
    rcases u with _ | (i | j) <;> rcases v with _ | (i' | j')
    · rfl
    · exact False.elim (nL i' huv.symm)
    · exact False.elim (nR j' huv.symm)
    · exact False.elim (nL i huv)
    · exact congrArg (fun x => some (Sum.inl x)) (fL.injective (Subtype.ext huv))
    · exact False.elim (nLR i j' huv)
    · exact False.elim (nR j huv)
    · exact False.elim (nLR i' j huv.symm)
    · exact congrArg (fun x => some (Sum.inr x)) (fR.injective (Subtype.ext huv))
  refine ⟨⟨f, hf⟩, ?_⟩
  intro u v huv
  rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;>
    simp_all [MixedStarArc, f]

/-- Explicit host size in terms of the cardinality of the source digraph. -/
theorem mixed_star_two_n_sub_three [Fintype V] (ha : IsTournament a) {d r : ℕ}
    (hd : 0 < d) (hr : 0 < r)
    (hm : 2 * Fintype.card (Option (Fin d ⊕ Fin r)) - 3 ≤ Fintype.card V) :
    ∃ f : Option (Fin d ⊕ Fin r) ↪ V,
      ∀ {u v}, MixedStarArc u v → a (f u) (f v) := by
  apply mixed_star_embeds a ha hd hr
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at hm
  omega

#print axioms mixed_star_embeds
#print axioms mixed_star_two_n_sub_three
end HubEmbedding



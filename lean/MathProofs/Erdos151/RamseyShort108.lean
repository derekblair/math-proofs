import MathProofs.Erdos151.RamseySixLower108
import MathProofs.Erdos151.RamseySixUpper108

/-! Use a row of length six minimizing the spare units on the row.
Only the restorations of orders 24 and 25 through this row require
prices beyond PairFloors and SixPairFloor. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Short108
open Frozen Parity104

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}

def lengths (s t : ℕ) := (s = 40 ∧ 2 ≤ t ∧ t ≤ 4) ∨ (s = 41 ∧ 2 ≤ t ∧ t ≤ 3)

def extra (s t : ℕ) : ℕ :=
  if s = 40 ∧ 3 ≤ t then 0 else if s = 41 ∧ t = 2 then 3 else 2

def Local (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ a b : Fin 6, b ≠ a → (row L a).card = 6 →
    let n := restoredOrder L {b,a}
    let d := extra (∑ x, (L x).card) (blank L).card
    0 < d → n = 24 ∨ n = 25 → 18*n + 2*d ≤ Gain106.arcs A L {b,a} + 320

private def gain (d n : ℕ) :=
  if n = 24 then d else if n = 25 then max 1 d else if n = 26 then 2 else 1

private theorem prices (p : PairFloors A L) (sixFloor : SixPairFloor A L)
    (localPrice : Local A L) (six : (row L a).card = 6) (ne : b ≠ a)
    (lo : 24 ≤ restoredOrder L {b,a}) :
    18 * restoredOrder L {b,a} +
      2 * gain (extra (∑ x, (L x).card) (blank L).card) (restoredOrder L {b,a}) ≤
      Gain106.arcs A L {b,a} + 320 := by
  obtain ⟨hi,h⟩ := p {b,a} (mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩)
  have late : restoredOrder L {b,a} ≠ 26 → pairLoss L {b,a} = 0 := fun e => by
    rw [pairLoss,if_neg e]
  let d := extra (∑ x, (L x).card) (blank L).card
  by_cases early : restoredOrder L {b,a} = 24 ∨ restoredOrder L {b,a} = 25
  · by_cases pos : 0 < d
    · have eq : gain d (restoredOrder L {b,a}) = d := by
        unfold gain
        split_ifs <;> omega
      rw [eq]
      exact localPrice a b ne six pos early
    rw [late (by omega),add_zero] at h
    have bonus : gain d (restoredOrder L {b,a}) ≤ pairBonus L {b,a} := by
      have hit : hasSixRow L {b,a} := ⟨b,a,ne,rfl,six⟩
      rcases early with e|e
      · rw [e]
        simp [gain,show d = 0 by omega]
      simp [gain,pairBonus,e,hit,show d = 0 by omega]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 bonus) _).trans h
  by_cases mid : restoredOrder L {b,a} = 26
  · have h26 : 152 ≤ Gain106.arcs A L {b,a} := sixFloor a b ne six mid
    rw [mid]
    change 18*26 + 2*2 ≤ _
    omega
  have bonus : pairBonus L {b,a} = 1 := by
    rcases (show restoredOrder L {b,a} = 27 ∨ restoredOrder L {b,a} = 28 by omega) with e|e
    · simp [pairBonus,e]
    simp [pairBonus,e,DeepFloors.base,ActiveCuts.seven]
  rw [bonus,late mid,add_zero] at h
  rw [gain,if_neg (fun e => early (.inl e)),if_neg (fun e => early (.inr e)),if_neg mid]
  exact h

/-- If a shortest row uses a spare, count one spare on every other
six. At 41 incidences this forces all the other rows to have length seven. -/
private theorem choose_row (long : ∀ i, 6 ≤ (row L i).card)
    (low : ∀ x, 7 ≤ deg A x) (d : DegreeBudget A L 131)
    (casesST : lengths (∑ x, (L x).card) (blank L).card) :
    ∃ a, (row L a).card = 6 ∧
      (spare A L a = 0 ∨ (spare A L a = 1 ∧ (blank L).card = 2 ∧
       ((∑ x, (L x).card) = 41 → ∀ b ∈ univ.erase a, 7 ≤ (row L b).card))) := by
  let S := univ.filter fun i => (row L i).card = 6
  unfold lengths at casesST
  have nonempty : S.Nonempty := by
    by_contra no
    have high (i) (m : i ∈ univ) : 7 ≤ (row L i).card := by
      have := long i
      by_contra! small
      exact no ⟨i,mem_filter.mpr ⟨m,by omega⟩⟩
    have t := sum_le_sum high
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_rows] at t
    omega
  obtain ⟨a,m,least⟩ := exists_min_image S (spare A L) nonempty
  have size := (mem_filter.mp m).2
  refine ⟨a,size,?_⟩
  by_cases zero : spare A L a = 0
  · exact Or.inl zero
  have fee (i) (j : i ∈ univ.erase a) : 7 ≤ (row L i).card + spare A L i := by
    have := long i
    by_cases e : (row L i).card = 6
    · have := least i (mem_filter.mpr ⟨(mem_erase.mp j).2,e⟩)
      omega
    omega
  have u := sum_le_sum fee
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,
    sum_add_distrib] at u
  have counts := sum_rows L
  rw [← add_sum_erase _ _ (mem_univ a)] at counts
  have cap := budget low d
  rw [← add_sum_erase _ _ (mem_univ a)] at cap
  refine Or.inr ⟨by omega,by omega,?_⟩
  intro eq b i
  have := single_le_sum (f := spare A L) (fun _ _ => Nat.zero_le _) i
  have := fee b i
  omega

/- For a row of length j, c + w*j is bounded by 2+2*j plus
twice the gain and twice the overlap. The first inequality below
asks for a strict contradiction after summing the five pairs. -/
set_option maxHeartbeats 2000000 in
private theorem rates {s t k : ℕ} (st : lengths s t)
    (key : k = 0 ∨ (k = 1 ∧ t = 2)) :
    ∃ c w : ℕ,
      10 + 2*(s-6) + 10*s + 2*(18+s) + 2*(44-s-t) + 8*k <
        510 + 5*c + w*(s-6) ∧
      ∀ j z n : ℕ, 6 ≤ j → j ≤ 8 → (s = 41 → k = 1 → 7 ≤ j) →
        n + 6 + j = 38 + z → n ≤ 28 →
        c + w*j ≤ 2 + 2*j + 2*(gain (extra s t) n + z) := by
  unfold lengths at st
  rcases (show (s = 40 ∧ 3 ≤ t) ∨ (s = 40 ∧ t = 2) ∨
      (s = 41 ∧ t = 3) ∨ (s = 41 ∧ t = 2 ∧ k = 0) ∨
      (s = 41 ∧ t = 2 ∧ k = 1) by omega) with h|h|h|h|h
  · refine ⟨18,0,by omega,?_⟩
    intro j z n lo hi _ eq top
    unfold gain extra
    split_ifs <;> omega
  · refine ⟨6,2,by omega,?_⟩
    intro j z n lo hi _ eq top
    unfold gain extra
    split_ifs <;> omega
  · refine ⟨6,2,by omega,?_⟩
    intro j z n lo hi _ eq top
    unfold gain extra
    split_ifs <;> omega
  · refine ⟨0,3,by omega,?_⟩
    intro j z n lo hi _ eq top
    unfold gain extra
    split_ifs <;> omega
  refine ⟨8,2,by omega,?_⟩
  intro j z n lo hi strong eq top
  have := strong h.1 h.2.2
  unfold gain extra
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
theorem short_row {X : Point → Finset Point} (r : ResidualGraph 131 131 X)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (need : ∀ y, 2 ≤ load r.graph y) (low : ∀ x, 7 ≤ deg r.graph x)
    (long : ∀ i, 6 ≤ (row L i).card)
    (d : DegreeBudget r.graph L 131) (p : PairFloors r.graph L)
    (sixFloor : SixPairFloor r.graph L) (localPrice : Local r.graph L)
    (st : lengths (∑ x, (L x).card) (blank L).card) : False := by
  have h := of_layer r ok
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  obtain ⟨a,six,key⟩ := choose_row long low d st
  have k : spare r.graph L a = 0 ∨ (spare r.graph L a = 1 ∧ (blank L).card = 2) :=
    key.imp_right fun e => ⟨e.1,e.2.1⟩
  obtain ⟨c,w,limit,rate⟩ := rates st k
  have line (b) (i : b ∈ univ.erase a) :
      102 + c + w*(row L b).card ≤
        2 + 2*(row L b).card + 2*(∑ x, (L x).card) +
        2*(links r.graph (row L a) (row L b) + Gain106.overlap L {b,a}) +
        2*spare r.graph L a + 2*spare r.graph L b := by
    have ne := (mem_erase.mp i).1
    have len := long b
    have top := h.thin.cap _ (subset_univ _) (h.row_ind b)
    have strong : (∑ x, (L x).card) = 41 → spare r.graph L a = 1 → 7 ≤ (row L b).card := by
      intro eq one
      exact ((key.resolve_left (by omega)).2.2 eq b i)
    have union : restoredOrder L {b,a} + (row L b).card + (row L a).card =
        38 + Gain106.overlap L {b,a} := Gain106.union_size L b a
    have n := (p {b,a} (mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩)).1
    have cost := lower h m (a := a) (b := b)
      (prices p sixFloor localPrice six ne (by omega))
    have unit := rate _ (Gain106.overlap L {b,a}) (restoredOrder L {b,a})
      len top strong (by omega) (by omega)
    omega
  have total := sum_le_sum line
  have count := sum_rows L
  rw [← add_sum_erase _ _ (mem_univ a)] at count
  have rest : (∑ b ∈ univ.erase a, (row L b).card) = (∑ x, (L x).card) - 6 := by omega
  have cap := budget low d
  rw [← add_sum_erase _ _ (mem_univ a)] at cap
  have paid := upper r ok need six
  rw [sum_add_distrib] at paid
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,
    card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin,rest] at total
  omega

end Erdos151.MarkSums.Short108

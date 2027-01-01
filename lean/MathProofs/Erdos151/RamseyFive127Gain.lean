import MathProofs.Erdos151.RamseyLowGain
import MathProofs.Erdos151.RamseySixEquality

/-! Distinguish the degree-five vertices with at least three marks.
Only these can take the full discount in both gain bounds. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five127
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

def markedFives (A : SimpleGraph Point) (L : Point → Label) :=
  univ.filter fun x => (neighborsIn A univ x).card = 5 ∧ 3 ≤ (L x).card

private theorem price : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    let v := 2*(i + 2*zeroWt i + (if i = 1 then 1 else 0)) + 4*(if i = 4 then 1 else 0)
    let a := gain i d + 2*(if d = 5 ∧ 3 ≤ i then 1 else 0)
    let u := if 0 < extra i then 1 else 0
    20 + v ≤ a + 3*d + 6*u + 3*(if d = 5 then 1 else 0) ∧
    3*(if d < 8 then 1 else 0) + v ≤ a + 3*u + 4 := by
  decide +kernel

theorem bounds (h : Rows A L) :
    let u := (supportOf fun x => extra (L x).card).card
    let f := (univ.filter fun x => (neighborsIn A univ x).card = 5).card
    let v := 2*((∑ x, (L x).card) + 2*(blank L).card + (once L).card) + 4*(quads L).card
    let a := gains A L + 2*(markedFives A L).card
    680 + v ≤ a + 3*mass A univ + 6*u + 3*f ∧
    3*(Low127.low A).card + v ≤ a + 3*u + 136 := by
  have each (x) (i : x ∈ univ) :=
    price (L x).card (by have := min_five h.thin x; have := h.degree x; omega)
      _ (h.thin.deg i) (min_five h.thin x) (h.degree x)
  have a := sum_le_sum fun x i => (each x i).1
  have b := sum_le_sum fun x i => (each x i).2
  have priv : (univ.filter fun x => (L x).card = 1) = once L := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_once]
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,priv,sum_const,
    smul_eq_mul,card_univ,Fintype.card_fin] at a b
  exact ⟨a,b⟩

theorem lower (h : Rows A L) (m : mass A univ = 254)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ x, (L x).card) = 41) :
    27 + 4*(quads L).card ≤ gains A L + 2*(markedFives A L).card ∧
      (markedFives A L).card ≤ 2 := by
  obtain ⟨a,b⟩ := bounds h
  rw [LowPairs.extra_support,t,p,s,m] at a
  rw [LowPairs.extra_support,t,p,s] at b
  constructor
  · by_cases small : (Low127.low A).card ≤ 10
    · have := Low127.few_fives h.thin m small
      omega
    omega
  exact FivePacking.at_most_two (F := markedFives A L) h.thin (by omega)
    fun _ i => (mem_filter.mp i).2.1

theorem counts (h : Rows A L) (m : mass A univ = 254)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ x, (L x).card) = 41) :
    (quads L).card ≤ 1 ∧ (triples L).card + 2*(quads L).card = 6 := by
  have cap := quad_charge h (by omega)
  rw [m] at cap
  have := SixBlanks.count_large h
  omega

end Erdos151.MarkSums.Five127

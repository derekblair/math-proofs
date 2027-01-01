import MathProofs.Erdos151.RamseyEightLedger
import MathProofs.Erdos151.RamseyEightPairCut

/-! Every blank spends seven degrees internally and on private groups.
A double touching a blank must supply both missing marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.EightBlanks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Finset Point}
  {x z : Point} {a b : Fin 6}

def smallMarks (L : Point → Label) := univ.filter fun i => (group L i).card = 2

theorem LowSet.small_size (u : LowSet A L X) : (smallMarks L).card = 2 := by
  have each (i : Fin 6) (_ : i ∈ univ) :
      (group L i).card + (if (group L i).card = 2 then 1 else 0) = 3 := by
    have := u.payment i
    split <;> omega
  have eq := sum_congr rfl each
  rw [sum_add_distrib,← Frozen.private_total,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin,u.sixteen] at eq
  unfold smallMarks
  omega

theorem LowSet.spent (u : LowSet A L X) (m : x ∈ blank L) :
    (neighborsIn A (blank L) x).card + (neighborsIn A (once L) x).card = 7 := by
  by_contra ne
  have strict := sum_lt_sum (s := blank L) (fun _ i => u.available i)
    ⟨x,m,lt_of_le_of_ne (u.available m) ne⟩
  rw [sum_add_distrib,sum_const,smul_eq_mul,u.eight] at strict
  change mass A (blank L) + links A (blank L) (once L) < 8 * 7 at strict
  have := u.totals.1
  have := u.count
  have := u.places.1
  omega

theorem LowSet.supplies (u : LowSet A L X) (m : x ∈ blank L)
    (j : z ∈ twice L) (e : A.Adj z x) (miss : (neighborsIn A (group L a) x).card = 0) :
    a ∈ L z := by
  by_contra no
  have pos : 1 ≤ (neighborsIn A (offRow L a) x).card :=
    card_pos.mpr ⟨z,mem_neighbors.mpr ⟨mem_filter.mpr ⟨j,no⟩,e.symm⟩⟩
  have space := u.rows.row_budget_on a {x}
  rw [links_flip A (offRow L a)] at space
  simp only [links,sum_singleton,card_singleton] at space
  have eq := private_sum A L x
  rw [← add_sum_erase _ _ (mem_univ a)] at eq
  have := u.spent m
  have := card_pos.mpr (u.cover a x m)
  omega

theorem LowSet.touch_low (u : LowSet A L X) (i : x ∈ X) (j : z ∈ twice L)
    (e : A.Adj z x) : L z = smallMarks L := by
  symm
  apply eq_of_subset_of_card_le
  · intro a k
    have two : (group L a).card = 2 := (mem_filter.mp k).2
    have zero : links A X (group L a) = 0 := by have := u.payment a; omega
    have le := single_le_sum (f := fun y => (neighborsIn A (group L a) y).card)
      (fun _ _ => Nat.zero_le _) i
    unfold links at zero
    exact u.supplies (u.sub i) j e (by omega)
  rw [u.small_size]
  exact (show (L z).card = 2 from (mem_filter.mp j).2).le

theorem LowSet.touch_high (u : LowSet A L X) (i : x ∈ blank L \ X)
    (j : z ∈ twice L) (e : A.Adj z x) (k : a ∈ L z) :
    (neighborsIn A (group L a) x).card = 0 ∧ (group L a).card = 3 := by
  have m := (mem_sdiff.mp i).1
  have size : (L z).card = 2 := (mem_filter.mp j).2
  have non (b) (v : b ∈ univ \ L z) : 1 ≤ (neighborsIn A (group L b) x).card :=
    Nat.one_le_iff_ne_zero.mpr fun zero => (mem_sdiff.mp v).2 (u.supplies m j e zero)
  have enough := sum_le_sum non
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,size] at enough
  have total := sum_sdiff (f := fun b => (neighborsIn A (group L b) x).card) (subset_univ (L z))
  rw [private_sum] at total
  have le := single_le_sum (f := fun b => (neighborsIn A (group L b) x).card)
    (fun _ _ => Nat.zero_le _) k
  have := u.spent m
  have := u.high x i
  have zero : (neighborsIn A (group L a) x).card = 0 := by omega
  refine ⟨zero,?_⟩
  rcases u.payment a with ⟨two,none,_⟩|big
  · have := small_hits u.rows u.eight u.sub u.places.1 u.low two none x i
    omega
  exact big.1

theorem LowSet.double_label (u : LowSet A L X) (j : z ∈ twice L) :
    L z = smallMarks L := by
  obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_filter.mp j).2
  by_contra different
  have hit : ¬ Silent A L z := by
    intro no
    obtain ⟨size,cost⟩ := u.rows.silent_cost ne lab no
    rw [u.eight] at size cost
    have := u.count
    have := u.places.1
    have := u.payment a
    have := u.payment b
    have sa : (group L a).card = 2 := by omega
    have sb : (group L b).card = 2 := by omega
    apply different
    apply eq_of_subset_of_card_le
    · rw [lab]
      exact insert_subset (mem_filter.mpr ⟨mem_univ _,sa⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,sb⟩))
    rw [u.small_size]
    exact (show (L z).card = 2 from (mem_filter.mp j).2).ge
  have high (y) (m : y ∈ blank L) (e : A.Adj z y) : y ∈ blank L \ X :=
    mem_sdiff.mpr ⟨m,fun i => different (u.touch_low i j e)⟩
  obtain ⟨y,v⟩ := card_pos.mp (show 0 < (neighborsIn A (blank L) z).card from
    Nat.one_le_iff_ne_zero.mpr hit)
  obtain ⟨m,e⟩ := mem_neighbors.mp v
  have left : a ∈ L z := by rw [lab]; simp
  have ga := (u.touch_high (high y m e) j e left).2
  have gb := (u.touch_high (high y m e) j e (show b ∈ L z by rw [lab]; simp)).2
  exact no_large_pair u.rows u.eight ne lab ga gb (by have := u.payment a; omega)
    (repeat_three u.rows u.eight ga) (fun w n f => (u.touch_high (high w n f) j f left).1)

end Erdos151.MarkSums.EightBlanks

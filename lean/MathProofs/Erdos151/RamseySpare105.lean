import MathProofs.Erdos151.RamseyHot104
import MathProofs.Erdos151.RamseyLinks

/-! The degree shortfall on single and double labels controls the
weighted contacts from blanks in the 131-edge test. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Spare105
open Parity104 Hot104 Frozen

variable {A : SimpleGraph V} {L : V → Label}

def spare (A : SimpleGraph V) (L : V → Label) (x : V) :=
  9 - (deg A x + max 1 (L x).card)

/-- When the two classes account for all spare units, every blank
has degree eight. A blank missing all positive weights would need
at least two spare units outside the double labels. -/
private theorem hits (cap : ∀ x, deg A x + max 1 (L x).card ≤ 9)
    (need : ∀ x, deg A x = 8 → 2 ≤ load A x)
    (spent : (∑ x ∈ once L, spare A L x) + (∑ x ∈ twice L, spare A L x) =
      ∑ x, spare A L x)
    (few : (∑ x ∈ once L, spare A L x) ≤ 1) :
    (blank L).card ≤ ∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, weight L y := by
  have outside := sum_sdiff (f := spare A L) (subset_univ (once L ∪ twice L))
  have dis : Disjoint (once L) (twice L) :=
    (Frozen.parts L).2.symm.mono_right subset_union_right
  rw [sum_union dis,spent] at outside
  have rest := sum_sdiff (f := spare A L) (subset_univ (twice L))
  have line (x) (i : x ∈ blank L) :
      1 ≤ ∑ y ∈ neighborsIn A univ x, weight L y := by
    have zero : (L x).card = 0 := (mem_filter.mp i).2
    have off : x ∈ univ \ (once L ∪ twice L) := by
      simp [mem_once,twice,zero]
    have d : deg A x = 8 := by
      have bound := single_le_sum (f := spare A L) (fun _ _ => Nat.zero_le _) off
      have upper := cap x
      have z : spare A L x = 0 := by omega
      unfold spare at z
      omega
    by_contra! low
    have small (y) (j : y ∈ neighborsIn A univ x) : (L y).card ≤ 1 := by
      have one := single_le_sum (f := weight L) (fun _ _ => Nat.zero_le _) j
      have z : weight L y = 0 := by omega
      unfold weight at z
      omega
    have sub : neighborsIn A univ x ⊆ univ \ twice L := by
      intro y j
      refine mem_sdiff.mpr ⟨mem_univ _,fun k => ?_⟩
      have := (mem_filter.mp k).2
      have := small y j
      omega
    have eq (y) (j : y ∈ neighborsIn A univ x) : Parity103.loss A y = spare A L y := by
      have := small y j
      change 8 - deg A y = 9 - (deg A y + max 1 (L y).card)
      omega
    have required := need x d
    unfold load at required
    rw [sum_congr rfl eq] at required
    have restLow := required.trans (sum_le_sum_of_subset (f := spare A L) sub)
    change (∑ y ∈ univ \ twice L, spare A L y) + (∑ y ∈ twice L, spare A L y) =
      ∑ y, spare A L y at rest
    change 2 ≤ ∑ y ∈ univ \ twice L, spare A L y at restLow
    omega
  simpa only [sum_const,smul_eq_mul,mul_one] using sum_le_sum line

theorem contacts (cap : ∀ x, deg A x + max 1 (L x).card ≤ 9)
    (need : ∀ x, deg A x = 8 → 2 ≤ load A x)
    (budget : (∑ x, spare A L x) + (blank L).card = 4) :
    let a := ∑ x ∈ once L, spare A L x
    let r := ∑ x ∈ twice L, spare A L x
    let c := ∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, weight L y
    (a+r+(blank L).card ≤ 4) ∧ ((blank L).card = 2 → r = 2 → 2 ≤ c) ∧
      ((blank L).card = 3 → a+r = 1 → 3 ≤ c) := by
  dsimp only
  have dis : Disjoint (once L) (twice L) :=
    (Frozen.parts L).2.symm.mono_right subset_union_right
  have bound := sum_le_sum_of_subset (f := spare A L) (subset_univ (once L ∪ twice L))
  rw [sum_union dis] at bound
  refine ⟨by omega,?_,?_⟩
  · intro t r
    exact t.ge.trans (hits cap need (by omega) (by omega))
  intro t ar
  exact t.ge.trans (hits cap need (by omega) (by omega))

/-- A triangle-free graph on at most three vertices has at most
one fewer edge than vertices when it is nonempty. -/
theorem small_mass (h : Thin A univ 8) (T : Finset V) (n : T.card ≤ 3) :
    mass A T ≤ 2*(T.card-1) := by
  by_cases pos : 0 < T.card
  · obtain ⟨v,m,mx⟩ := exists_max_image T (fun x => (neighborsIn A T x).card) (card_pos.mp pos)
    let B := neighborsIn A T v
    have sub : B ⊆ T := filter_subset _ _
    have eq : T \ B ∪ B = T := sdiff_union_of_subset sub
    have dis : Disjoint (T \ B) B := sdiff_disjoint
    have l : links A (T \ B) T ≤ (T \ B).card * B.card := by
      have u := sum_le_sum (s := T \ B) (fun i a => mx i (mem_sdiff.mp a).1)
      rw [sum_const,smul_eq_mul] at u
      exact u
    have b : links A B T ≤ links A (T \ B) T := by
      have t := links_mono (G := A) (U := T \ B) sub
      rw [links_flip A T] at t
      have ind : Independent A B := neighbors_independent (h.restrict (subset_univ T)).tf m
      calc
        links A B T = links A B (T \ B ∪ B) := congrArg (links A B) eq.symm
        _ ≤ _ := by
          rw [links_split dis,links_independent ind,add_zero]
          exact t
    have t := links_add (G := A) (U := T) dis
    rw [eq,links_self] at t
    rw [card_sdiff_of_subset sub] at l
    have ub : B.card ≤ 3 := (card_le_card sub).trans n
    generalize B.card = j at *
    interval_cases j <;> omega
  rw [card_eq_zero.mp (show T.card = 0 by omega)]
  simp [mass]

end Erdos151.Spare105

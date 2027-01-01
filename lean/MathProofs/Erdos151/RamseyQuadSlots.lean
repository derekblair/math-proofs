import MathProofs.Erdos151.RamseyMarkSlots
import MathProofs.Erdos151.RamseyTallContacts
import MathProofs.Erdos151.RamseyDoubleWalk

/-! A quad with many positive neighbors leaves few private vertices
on the two opposite marks. Charge the other four rows separately. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen TripleBlocks Heavy

variable {A : SimpleGraph Point} {L : Point → Label}

theorem quad_contacts (h : Rows A L) (c : CoversBlanks A L) (lo : 4 ≤ (blank L).card)
    {K : Label} (four : K.card = 4) :
    ((blank L).card - 4) * privateSum L K + 48 ≤
      (∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, (L y).card) + 6*(blank L).card := by
  have size : (other K).card = 2 := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,four]
  have left := sum_le_sum (s := K) fun a _ => group_contact_line h c lo a
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,sum_add_distrib,sum_const,
    smul_eq_mul,four] at left
  have basic (a) (_ : a ∈ other K) : (blank L).card ≤ links A (blank L) (row L a) := by
    have floor := row_contact_floor h c a
    split at floor <;> omega
  have right := sum_le_sum basic
  rw [sum_const,smul_eq_mul,size] at right
  have both := sum_sdiff (f := fun a => links A (blank L) (row L a)) (subset_univ K)
  rw [row_contacts] at both
  unfold other at right
  unfold privateSum
  omega

/-- Erasing a quad costs twelve per positive neighbor in twice
the ordered weight. Only the opposite two marks can carry them. -/
theorem quad_weight_count (h : Rows A L) {x : Point} (four : (L x).card = 4) :
    let c := (neighborsIn A ((supportOf fun y => extra (L y).card).erase x) x).card
    (once L).card + 2*c ≤ privateSum L (L x) + 10 ∧
      2 * weighted A (fun y => extra (L y).card) ≤ ((∑ y, extra (L y).card) - 3)^2 + 12*c := by
  have quad : x ∈ quads L := mem_filter.mpr ⟨mem_univ _,four⟩
  let w := fun y => extra (L y).card
  let U := supportOf w
  have many (y) (i : y ∈ U) : 2 ≤ (L y).card := by
    have : 0 < (L y).card - 1 := (mem_filter.mp i).2
    omega
  have val : w x = 3 := by change (L x).card - 1 = 3; omega
  have i : x ∈ U := mem_filter.mpr ⟨mem_univ _,show 0 < w x by omega⟩
  have left : (∑ y ∈ U.erase x, w y) = (∑ y, extra (L y).card) - 3 := by
    have same : (∑ y ∈ U, w y) = ∑ y, extra (L y).card := by
      apply sum_subset (subset_univ U)
      intro y _ n
      exact Nat.eq_zero_of_not_pos fun q => n (mem_filter.mpr ⟨mem_univ _,q⟩)
    rw [← add_sum_erase _ _ i,val] at same
    omega
  have two (y) (j : y ∈ U.erase x) := many y (mem_erase.mp j).2
  have slots := neighbor_slots h x two
  have rem : (other (L x)).card = 2 := by
    rw [other,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,four]
  dsimp only at slots
  rw [rem] at slots
  have load_card : load A w (U.erase x) x = (neighborsIn A (U.erase x) x).card := by
    have one (y) (j : y ∈ neighborsIn A (U.erase x) x) : w y = 1 := by
      have le := quad_neighbor h quad (mem_neighbors.mpr ⟨mem_univ y,(mem_neighbors.mp j).2⟩)
      have := two y (mem_neighbors.mp j).1
      change (L y).card - 1 = 1
      omega
    rw [load,sum_congr rfl one,sum_const,smul_eq_mul,mul_one]
  have part := private_split L (L x)
  change (once L).card + 2*(neighborsIn A (U.erase x) x).card ≤ privateSum L (L x) + 10 ∧
    2 * weighted A w ≤ ((∑ y, extra (L y).card) - 3)^2 + 12*(neighborsIn A (U.erase x) x).card
  refine ⟨by omega,?_⟩
  have upper := LowPairs.square h.thin.tf w (U.erase x)
  rw [left] at upper
  rw [← restrict_total]
  change 2 * total A w U U ≤ _
  have eq := LowPairs.total_add (A := A) (w := w) (notMem_erase x U)
  rw [insert_erase i,val] at eq
  omega

theorem quad_weight (h : Rows A L) {x : Point} (four : (L x).card = 4) :
    ∃ c : ℕ, (once L).card + 2*c ≤ privateSum L (L x) + 10 ∧
      2 * weighted A (fun y => extra (L y).card) ≤ ((∑ y, extra (L y).card) - 3)^2 + 12*c :=
  ⟨_,quad_weight_count h four⟩

private theorem quad_arithmetic {t p r c g w : ℕ}
    (lo : 4 ≤ t) (hi : t ≤ 8) (full : 2*t+p = 32) (groups : r ≤ 16)
    (slots : p+2*c ≤ r+10) (gain : 49 ≤ g+3*(t+2))
    (base : 16*t+2*g ≤ w+82) (rows : (t-4)*r+4*t+2*g ≤ w+34)
    (cap : 2*w ≤ (t+3)^2 + 12*c) : False := by
  interval_cases t <;> norm_num at * <;> omega

theorem no_quad_slots (h : Rows A L) (m : mass A univ = 252)
    (s : (∑ x, (L x).card) = 40) (lo : 4 ≤ (blank L).card) (hi : (blank L).card ≤ 8)
    (full : 2*(blank L).card + (once L).card = 32)
    (base : 16*(blank L).card + 2*gains A L ≤ weighted A (fun y => extra (L y).card) + 82)
    (rows : ∀ K : Label, K.card = 4 →
      ((blank L).card-4)*privateSum L K + 4*(blank L).card + 2*gains A L ≤
        weighted A (fun y => extra (L y).card) + 34) :
    ∀ x, (L x).card ≤ 3 := by
  intro x
  by_contra! big
  have four : (L x).card = 4 := by
    have := h.degree x
    have := min_five h.thin x
    omega
  have quad : x ∈ quads L := mem_filter.mpr ⟨mem_univ _,four⟩
  let w := fun y => extra (L y).card
  let U := supportOf w
  have size : U.card = (blank L).card + 2 := by
    have eq : U.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
    omega
  have many (y) (i : y ∈ U) : 2 ≤ (L y).card := by
    have : 0 < (L y).card - 1 := (mem_filter.mp i).2
    omega
  have low (y) (i : y ∈ U) : (neighborsIn A univ y).card ≤ 7 := by
    have := h.degree y
    have := many y i
    omega
  have gain : 49 ≤ gains A L + 3*((blank L).card + 2) := by
    have spare : 7*U.card < links A U univ + 8 := by
      by_contra! spent
      have := (no_five_of_cost h m U spent).2 x
      have := quad_degree h quad
      omega
    rw [(low_walk h.thin low).1] at spare
    have pos := card_pos.mpr (show (quads L).Nonempty from ⟨x,quad⟩)
    obtain ⟨f,_,cost,pay⟩ := support_cost h m
    rw [extra_weight,s] at pay
    have bound : 145 ≤ 3*gains A L + 9*U.card := by omega
    omega
  have priv := private_bound h (L x)
  rw [four] at priv
  obtain ⟨n,slots,cap⟩ := quad_weight h four
  rw [extra_weight,s,show 40+(blank L).card-34-3 = (blank L).card+3 by omega] at cap
  exact quad_arithmetic lo hi full priv slots gain base (rows _ four) cap

end Erdos151.MarkSums

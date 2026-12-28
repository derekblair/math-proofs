import MathProofs.Erdos151.RamseyTwoTriples
import MathProofs.Erdos151.RamseyQuadSlots
import MathProofs.Erdos151.RamseyTenReserve

/-! Five blanks and 21 private vertices at 39 incidences. In addition
to the exact blank ledger use all 33 compulsory row contacts. This
keeps the cost of the actual degrees on the positive support. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixDoubles
open Frozen TripleBlocks TripleWalks

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}
  {U T : Finset Point} {x y : Point}

set_option synthInstance.maxSize 2048 in
theorem budgets (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (upper : mass g.graph univ ≤ 256) (t : (blank L).card = 5) (p : (once L).card = 21)
    (s : (∑ x, (L x).card) = 39) :
    let w := fun y => extra (L y).card
    let c := ∑ z, extraCost g.graph L z
    38 + 4*c ≤ weighted g.graph w ∧
      3*links g.graph (supportOf w) univ + 2*c ≤ weighted g.graph w + 108 := by
  have h := of_layer g ok
  have hit := blank_deficit h upper
  have exactCost := five_exact39 long ok g s t
  have cap := five_blank_edges h t (by omega)
  have total := gain39 long ok g s
  rw [row_contacts] at total
  have full := full_group_contacts h (covers_blanks ok) (by omega)
  rw [t,p] at full
  let U := supportOf fun y => extra (L y).card
  have out (y) (j : y ∉ U) : (L y).card ≤ 1 := by
    by_contra! big
    exact j (mem_filter.mpr ⟨mem_univ _,show 0 < (L y).card - 1 by omega⟩)
  have outside := outside_gain h out
  have size : U.card = 8 := by
    unfold U
    rw [LowPairs.extra_support,t,p]
  rw [size] at outside
  change 38 + 4*(∑ z, extraCost g.graph L z) ≤ weighted g.graph (fun y => extra (L y).card) ∧
    3*links g.graph U univ + 2*(∑ z, extraCost g.graph L z) ≤
      weighted g.graph (fun y => extra (L y).card) + 108
  constructor <;> omega

theorem small_labels (h : Rows A L) (p : (once L).card = 21)
    (weight : (∑ z, extra (L z).card) = 10)
    (need : 38 ≤ weighted A (fun z => extra (L z).card)) : ∀ z, (L z).card ≤ 3 := by
  intro z
  by_contra! big
  have four : (L z).card = 4 := by
    have := h.degree z
    have := min_five h.thin z
    omega
  obtain ⟨c,slots,cap⟩ := quad_weight h four
  have b := private_bound h (L z)
  rw [four] at b
  rw [weight] at cap
  omega

theorem joined_slots (h : Rows A L) (sub : T ⊆ U)
    (shape : ∀ v ∈ U, extra (L v).card = 1 + if v ∈ T then 1 else 0)
    (p : (once L).card = 21) (a : (L x).card = 3) (b : (L y).card = 3)
    (e : A.Adj x y) (pair : T = {x,y}) :
    mass A T = 2 ∧ links A T U ≤ 6 := by
  have mx : x ∈ T := by rw [pair]; simp
  have my : y ∈ T := by rw [pair]; simp
  have first := card_pos.mpr (show (neighborsIn A T x).Nonempty from
    ⟨y,mem_neighbors.mpr ⟨my,e⟩⟩)
  have second := card_pos.mpr (show (neighborsIn A T y).Nonempty from
    ⟨x,mem_neighbors.mpr ⟨mx,e.symm⟩⟩)
  have left := triple_slots h sub shape a
  have right := triple_slots h sub shape b
  rw [DoubleSides.complementary h a b e,other_other] at right
  have := private_split L (L x)
  have cap := LowPairs.mass_bound h.thin.tf T
  rw [show T.card = 2 by rw [pair,card_pair_eq_two_iff.mpr e.ne]] at cap
  have split (D : Finset Point) : links A T D =
      (neighborsIn A D x).card + (neighborsIn A D y).card := by rw [pair,links,sum_pair e.ne]
  have eq := split T
  rw [links_self] at eq
  rw [split U]
  constructor <;> omega

theorem support_degrees (h : Rows A L) (sub : T ⊆ U) (size : U.card = 8)
    (a : (L x).card = 3) (b : (L y).card = 3) (ne : x ≠ y) (pair : T = {x,y}) :
    40 + extraCost A L x + extraCost A L y +
      (∑ z ∈ U \ T, ((neighborsIn A univ z).card - 5)) ≤ links A U univ := by
  have triple (z) (three : (L z).card = 3) :
      5 + extraCost A L z ≤ (neighborsIn A univ z).card := by
    have := min_five h.thin z
    unfold extraCost surcharge
    split_ifs <;> omega
  have line (z) (_ : z ∈ U \ T) :
      5 + ((neighborsIn A univ z).card - 5) = (neighborsIn A univ z).card := by
    have := min_five h.thin z
    omega
  have six : (U \ T).card = 6 := by
    rw [card_sdiff_of_subset sub,size,pair,card_pair_eq_two_iff.mpr ne]
  have sum := sum_congr rfl line
  rw [sum_add_distrib,sum_const,smul_eq_mul,six] at sum
  have part := links_add (G := A) (U := univ) (show Disjoint (U \ T) T from sdiff_disjoint)
  have both : links A T univ = (neighborsIn A univ x).card + (neighborsIn A univ y).card := by
    rw [pair,links,sum_pair ne]
  rw [sdiff_union_of_subset sub,both] at part
  have := triple x a
  have := triple y b
  unfold links at part ⊢
  omega

end Erdos151.MarkSums.SixDoubles

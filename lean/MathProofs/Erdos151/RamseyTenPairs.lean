import MathProofs.Erdos151.RamseyMissedBlanks
import MathProofs.Erdos151.RamseyDistinctDoubles

/-! A repeated pair at the ten-double boundary would use both
available contacts. The two blanks it meets must also meet a
private group on one of those marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

private theorem extra_contact (h : Rows A L) (c : CoversBlanks A L)
    (t : (blank L).card = 5) {H : Finset Point} (sub : H ⊆ blank L)
    (size : H.card = 2) (ind : Independent A H) (a : Fin 6)
    (hit : ∀ v ∈ H, ∃ z, A.Adj v z ∧ a ∈ L z ∧ (L z).card = 2)
    (big : 3 ≤ (group L a).card) : 6 ≤ links A (blank L) (row L a) := by
  obtain ⟨v,j,y,k,e⟩ : ∃ v ∈ H, ∃ y ∈ group L a, A.Adj v y := by
    by_contra! no
    obtain ⟨cap,free⟩ := h.private_part a
    have u := cap.cap (H ∪ group L a) (union_subset_union sub Subset.rfl) (by
      intro x y i j e
      rcases mem_union.mp i with l|l <;> rcases mem_union.mp j with r|r
      · exact ind l r e
      · exact no x l y r e
      · exact no y r x l e.symm
      exact free l r e)
    rw [card_union_of_disjoint ((blank_disjoint L a).mono_left sub)] at u
    omega
  obtain ⟨z,f,m,two⟩ := hit v j
  have ne : y ≠ z := by
    intro eq
    rw [← eq,(mem_filter.mp k).2,card_singleton] at two
    omega
  have high : 1 < (neighborsIn A (row L a) v).card :=
    one_lt_card.mpr ⟨y,mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,by
      rw [(mem_filter.mp k).2]; exact mem_singleton_self _⟩,e⟩,
      z,mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,m⟩,f⟩,ne⟩
  have low (u) (i : u ∈ blank L) : 1 ≤ (neighborsIn A (row L a) u).card :=
    card_pos.mpr (c a u i)
  have more := sum_lt_sum low ⟨v,sub j,high⟩
  rw [sum_const,smul_eq_mul,mul_one,t] at more
  exact more

theorem ten_distinct (h : Rows A L) (c : CoversBlanks A L) (upper : mass A univ ≤ 256)
    (t : (blank L).card = 5) (p : (once L).card = 19) (edges : mass A (blank L) = 10)
    (paid : 3 ≤ gains A L) (cheap : blankLoad A L + gains A L ≤ 5)
    (budget : (∑ a, links A (blank L) (row L a)) ≤ 32)
    {x y : Point} (ne : x ≠ y) (two : (L x).card = 2) (same : L x = L y) : False := by
  obtain ⟨a,b,d,eq⟩ := card_eq_two.mp two
  have pair := h.repeated_pair d ne eq (same.symm.trans eq)
  have spent := sum_le_sum_of_subset
    (f := fun v => (neighborsIn A (blank L) v).card * extra (L v).card)
    (subset_univ ({x,y} : Finset Point))
  rw [sum_pair ne,← same,two,show extra 2 = 1 by rfl,mul_one,mul_one] at spent
  change _ ≤ blankLoad A L at spent
  have bm : b ∈ univ.erase a := mem_erase.mpr ⟨d.symm,mem_univ _⟩
  have rest := sum_le_sum (s := (univ.erase a).erase b) fun i _ =>
    group_contact_line h c (by omega) i
  simp only [t,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_erase_of_mem bm,
    card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin] at rest
  rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ bm] at p
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ bm] at budget
  have floor (i) : 5 ≤ links A (blank L) (row L i) := by
    have f := row_contact_floor h c i
    split at f <;> omega
  have := floor a
  have := floor b
  let H := neighborsIn A (blank L) x ∪ neighborsIn A (blank L) y
  obtain ⟨size,ind⟩ := two_contacts h upper t edges cheap ne two same (by omega) (by omega)
  have sub : H ⊆ blank L := union_subset (filter_subset _ _) (filter_subset _ _)
  have hit (i) (u : i ∈ L x) (v) (j : v ∈ H) :
      ∃ z, A.Adj v z ∧ i ∈ L z ∧ (L z).card = 2 := by
    rcases mem_union.mp j with l|r
    · exact ⟨x,(mem_neighbors.mp l).2.symm,u,two⟩
    exact ⟨y,(mem_neighbors.mp r).2.symm,same.subset u,by rw [← same,two]⟩
  have large : 3 ≤ (group L a).card ∨ 3 ≤ (group L b).card := by omega
  rcases large with big|big
  · have := extra_contact h c t sub size ind a (hit a (by rw [eq]; simp)) big
    omega
  have := extra_contact h c t sub size ind b (hit b (by rw [eq]; simp)) big
  omega

set_option synthInstance.maxSize 2048 in
theorem no_ten_doubles (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (upper : (∑ x, (X x).card) ≤ 256) (s : (∑ x, (L x).card) = 39)
    (t : (blank L).card = 5) (p : (once L).card = 19) : False := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have c := covers_blanks ok
  have cap := g.mass_eq.le.trans upper
  obtain ⟨_,edges,paid,cheap,budget,weight⟩ := ten_reserve h cap s t p (five_exact39 long ok g s t)
  let w := fun x => extra (L x).card
  let U := supportOf w
  have ten : U.card = 10 := by rw [LowPairs.extra_support,t,p]
  have two (y) (i : y ∈ U) : (L y).card = 2 := by
    have : 0 < (L y).card - 1 := (mem_filter.mp i).2
    have := label_limit L y
    omega
  have inj : Set.InjOn L ↑U := by
    intro x i y _ same
    by_contra ne
    exact ten_distinct h c cap t p edges paid cheap budget ne (two x i) same
  have bound := DoubleLabels.distinct_mass h two inj
  rw [ten] at bound
  have unit (y) (i : y ∈ U) : w y = 1 := by change (L y).card - 1 = 1; rw [two y i]
  have eq : weighted g.graph w = mass g.graph U :=
    (Heavy.restrict_total g.graph w).symm.trans
      (LowPairs.unit_total (A := g.graph) (D := U) (w := w) unit)
  omega

end Erdos151.MarkSums

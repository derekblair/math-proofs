import MathProofs.Erdos151.RamseyFive129Limits

/-! Reserve the whole row of the three-element private group. The
other five groups leave at most one contact for vertices outside this
row. A silent triple outside it would give a cap-five graph on the
blanks and three full groups, with at most nineteen contacts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FullSide
open Frozen

def Obstruction : Prop :=
  ∀ {A : SimpleGraph Point} {D P Q R : Finset Point},
    Thin A D 3 → D.card = 5 → mass A D = 4 →
    Disjoint D P → Disjoint D Q → Disjoint D R →
    Disjoint P Q → Disjoint P R → Disjoint Q R →
    P.card = 4 → Q.card = 4 → R.card = 4 →
    Thin A (D ∪ P) 4 → Thin A (D ∪ Q) 4 → Thin A (D ∪ R) 4 →
    Independent A P → Independent A Q → Independent A R →
    Thin A (D ∪ P ∪ Q ∪ R) 5 →
    links A D P + links A D Q + links A D R ≤ 19 → False

variable {A : SimpleGraph Point} {L : Point → Label} {w a b d : Fin 6}

private theorem off_contacts (f : FiveBudget A L w) {T : Finset Point}
    (away : ∀ z ∈ T, 2 ≤ (L z).card ∧ w ∉ L z) :
    links A T (blank L) ≤ 1 := by
  let U := row L w \ group L w
  have dis : Disjoint U T := disjoint_left.mpr fun z i j =>
    (away z j).2 (mem_filter.mp (mem_sdiff.mp i).1).2
  have big (z) (i : z ∈ U ∪ T) : 2 ≤ (L z).card := by
    rcases mem_union.mp i with k|k
    · obtain ⟨r,out⟩ := mem_sdiff.mp k
      have m : w ∈ L z := (mem_filter.mp r).2
      by_contra! small
      have eq : {w} = L z := eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
        (by rw [card_singleton]; omega)
      exact out (mem_filter.mpr ⟨mem_univ _,eq.symm⟩)
    exact (away z k).1
  have budget := blank_contact_budget f.toRows big
  rw [f.four,f.five,once,links_groups (group_partition L),← add_sum_erase _ _ (mem_univ w),
    links_flip A (blank L) (U ∪ T),links_add dis] at budget
  have sub : group L w ⊆ row L w := by
    intro z i
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp i).2]; simp⟩
  have row_sum := links_add (G := A) (U := blank L)
    (show Disjoint (row L w \ group L w) (group L w) from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,links_flip A (row L w)] at row_sum
  have cover := sum_le_sum (s := blank L) fun z i =>
    (show 1 ≤ (neighborsIn A (row L w) z).card from card_pos.mpr (f.covers w z i))
  rw [sum_const,smul_eq_mul,mul_one,f.five] at cover
  change 5 ≤ links A (blank L) (row L w) at cover
  have each (i) (m : i ∈ univ.erase w) : 6 ≤ links A (group L i) (blank L) := by
    rw [links_flip]
    exact f.six (mem_erase.mp m).1
  have cost := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at cost
  unfold U at budget
  omega

private theorem three_cost (f : FiveBudget A L w) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (aw : a ≠ w) (bw : b ≠ w) (dw : d ≠ w) :
    links A (blank L) (group L a) + links A (blank L) (group L b) +
      links A (blank L) (group L d) ≤ 19 := by
  have ma : a ∈ univ.erase w := mem_erase.mpr ⟨aw,mem_univ _⟩
  have mb : b ∈ (univ.erase w).erase a :=
    mem_erase.mpr ⟨ab.symm,mem_erase.mpr ⟨bw,mem_univ _⟩⟩
  have md : d ∈ ((univ.erase w).erase a).erase b :=
    mem_erase.mpr ⟨bd.symm,mem_erase.mpr ⟨ad.symm,mem_erase.mpr ⟨dw,mem_univ _⟩⟩⟩
  have rest := sum_le_sum (s := (((univ.erase w).erase a).erase b).erase d) fun i m =>
    f.six (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp m).2).2).2).1
  rw [sum_const,smul_eq_mul,card_erase_of_mem md,card_erase_of_mem mb,
    card_erase_of_mem ma,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at rest
  have budget := f.toRows.reserved f.covers w
  rw [f.four,f.five,← add_sum_erase _ _ ma,← add_sum_erase _ _ mb,
    ← add_sum_erase _ _ md] at budget
  omega

private theorem side_cap (h : Rows A L) {z : Point} (three : (L z).card = 3)
    (lab : L z = {a,b,d}) (silent : ¬ (neighborsIn A (blank L) z).Nonempty) :
    Thin A (blank L ∪ group L a ∪ group L b ∪ group L d) 5 := by
  refine ⟨(h.thin.restrict (subset_univ _)).tf,?_⟩
  intro I sub ind
  have info (x) (i : x ∈ I) : L x ⊆ L z ∧ x ≠ z ∧ ¬ A.Adj z x := by
    have single (j : Fin 6) (m : j ∈ L z) (k : x ∈ group L j) :
        L x ⊆ L z ∧ x ≠ z ∧ ¬ A.Adj z x := by
      have eq := (mem_filter.mp k).2
      have xj : j ∈ L x := by rw [eq]; simp
      refine ⟨by rw [eq]; exact singleton_subset_iff.mpr m,?_,
        fun e => disjoint_left.mp (h.apart z x e) m xj⟩
      intro same
      rw [same] at eq
      rw [eq,card_singleton] at three
      omega
    have member := sub i
    simp only [mem_union] at member
    rcases member with ((k|k)|k)|k
    · have zero : (L x).card = 0 := (mem_filter.mp k).2
      exact ⟨by rw [card_eq_zero.mp zero]; exact empty_subset _,
        fun same => by rw [same] at zero; omega,
        fun e => silent ⟨x,mem_neighbors.mpr ⟨k,e⟩⟩⟩
    · exact single a (by rw [lab]; simp) k
    · exact single b (by rw [lab]; simp) k
    exact single d (by rw [lab]; simp) k
  have cap := h.marks (insert z I) (ind.insert_with fun x i => (info x i).2.2)
  have inc : (insert z I).biUnion L ⊆ L z := by
    intro j m
    obtain ⟨x,i,k⟩ := mem_biUnion.mp m
    rcases mem_insert.mp i with rfl|i
    · exact k
    exact (info x i).1 k
  rw [card_insert_of_notMem (fun i => (info z i).2.1 rfl)] at cap
  have := card_le_card inc
  omega

theorem concentration (h : Rows A L) (c : CoversBlanks A L)
    (t : (blank L).card = 5) (p : (once L).card = 23)
    (small : ∀ z, (L z).card ≤ 3) (no : Obstruction) :
    ∃ w : Fin 6, ((supportOf fun z => extra (L z).card).filter fun z => w ∉ L z).card ≤ 1 ∧
      ∀ z, 2 ≤ (L z).card → w ∉ L z → (neighborsIn A (blank L) z).Nonempty := by
  obtain ⟨w,g⟩ := h.short_group p
  have f : FiveBudget A L w := ⟨h,c,t,g⟩
  have hit (z) (big : 2 ≤ (L z).card) (out : w ∉ L z) :
      (neighborsIn A (blank L) z).Nonempty := by
    by_contra silent
    by_cases two : (L z).card = 2
    · exact out (f.meet z (mem_filter.mpr ⟨mem_univ _,two⟩)
        (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp silent)))
    have three : (L z).card = 3 := by have := small z; omega
    obtain ⟨a,b,d,ab,ad,bd,lab⟩ := card_eq_three.mp three
    rw [lab,mem_insert,mem_insert,mem_singleton,not_or,not_or] at out
    have aw := Ne.symm out.1
    have bw := Ne.symm out.2.1
    have dw := Ne.symm out.2.2
    exact no h.blanks t f.four (blank_disjoint L a) (blank_disjoint L b) (blank_disjoint L d)
      (groups_disjoint ab) (groups_disjoint ad) (groups_disjoint bd)
      (g.2 a aw) (g.2 b bw) (g.2 d dw)
      (h.private_part a).1 (h.private_part b).1 (h.private_part d).1
      (h.private_part a).2 (h.private_part b).2 (h.private_part d).2
      (side_cap h three lab silent) (three_cost f ab ad bd aw bw dw)
  refine ⟨w,?_,hit⟩
  let T := (supportOf fun z => extra (L z).card).filter fun z => w ∉ L z
  have away (z) (i : z ∈ T) : 2 ≤ (L z).card ∧ w ∉ L z := by
    obtain ⟨j,out⟩ := mem_filter.mp i
    have pos : 0 < (L z).card - 1 := (mem_filter.mp j).2
    exact ⟨by omega,out⟩
  have pay := sum_le_sum (s := T) fun z i =>
    (show 1 ≤ (neighborsIn A (blank L) z).card from
      card_pos.mpr (hit z (away z i).1 (away z i).2))
  rw [sum_const,smul_eq_mul,mul_one] at pay
  exact pay.trans (off_contacts f away)

end Erdos151.MarkSums.FullSide

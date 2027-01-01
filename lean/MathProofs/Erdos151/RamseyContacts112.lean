import MathProofs.Erdos151.RamseyLinkedGraph110

/-! The nine prices touching two linked sixes. Count contacts to
the surviving doubles from the union of the two rows. The shared
vertex contributes its contacts twice in the original sum. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Contacts112
open Frozen LinkedRows110
open LinkedGraph110 (graph price)

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset Mark} {a b : Mark} {z : Fin 34}

private theorem two (h : Double106.Layout A L) (g : Good (graph L) a) :
    (through L a).card = 2 := (LinkedGraph110.frequency h a).symm.trans g.1

private theorem through_sub (L : Fin 34 → Finset Mark) (a : Mark) :
    through L a ⊆ row L a := fun _ i => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp i).2⟩

theorem five (h : Double106.Layout A L) (small : ∀ x, (L x).card ≤ 2)
    (ga : Good (graph L) a) (gb : Good (graph L) b) (e : (graph L).Adj a b) :
    (twice L \ (row L a ∪ row L b)).card = 5 := by
  have eq : twice L ∩ (row L a ∪ row L b) = through L a ∪ through L b := by
    ext x
    simp only [mem_inter,mem_union,row,through,mem_filter,mem_univ,true_and,and_or_left]
  have one : (through L a ∩ through L b).card = 1 := by
    have le := card_le_card (inter_subset_inter (through_sub L a) (through_sub L b))
    rw [LinkedGraph110.overlap h small e.ne,ite_eq_left e] at le
    obtain ⟨_,x,i,j,k⟩ := e
    exact le_antisymm le (card_pos.mpr ⟨x,mem_inter.mpr
      ⟨mem_filter.mpr ⟨i,j⟩,mem_filter.mpr ⟨i,k⟩⟩⟩)
  have n := card_union_add_card_inter (through L a) (through L b)
  rw [one,two h ga,two h gb] at n
  rw [card_sdiff,inter_comm,eq,h.size]
  omega

private theorem split_row (h : Double106.Layout A L) (small : ∀ x, (L x).card ≤ 2)
    (a : Mark) (S : Finset (Fin 34)) :
    links A (row L a) S = links A (group L a) S + links A (through L a) S := by
  have dis : Disjoint (group L a) (through L a) := by
    apply disjoint_left.mpr
    intro x i j
    have n := (mem_filter.mp (mem_filter.mp j).1).2
    rw [(mem_filter.mp i).2,card_singleton] at n
    omega
  have inc : group L a ⊆ row L a := fun _ i =>
    mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp i).2]; simp⟩
  have eq := eq_of_subset_of_card_le (union_subset inc (through_sub L a))
    (by rw [card_union_of_disjoint dis,h.full,LinkedGraph110.length h small,
      LinkedGraph110.frequency h])
  rw [← eq,links_add dis]

/-- A double is counted twice and a blank is missed. -/
private theorem tally (A : SimpleGraph (Fin 34)) (small : ∀ x, (L x).card ≤ 2)
    (U : Finset (Fin 34)) :
    (∑ i, links A U (row L i)) + links A U (blank L) =
      links A U univ + links A U (twice L) := by
  have count : (∑ i, links A U (row L i)) =
      ∑ x, (L x).card * (neighborsIn A U x).card := by
    simp_rw [links_flip A U (row L _)]
    simp only [links,row,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
  rw [count,links_flip A U (blank L),links_flip A U univ,links_flip A U (twice L)]
  simp only [links,blank,twice,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have := small x
  rcases (show (L x).card = 0 ∨ (L x).card = 1 ∨ (L x).card = 2 by omega) with n|n|n <;>
    simp [n] <;> omega

private theorem side (h : Double106.Layout A L) (small : ∀ x, (L x).card ≤ 2)
    (ga : Good (graph L) a) :
    total (price A L) a + links A (row L a) (blank L) ≤
      46 + links A (row L a) (twice L) := by
  have raw := tally A small (row L a)
  rw [← add_sum_erase _ _ (mem_univ a),links_independent (h.rows.row_ind a),zero_add,
    split_row h small a univ] at raw
  have first := sum_le_sum (s := group L a) fun x _ => h.rows.thin.deg (mem_univ x)
  rw [sum_const,smul_eq_mul,h.full] at first
  change links A (group L a) univ ≤ 4*8 at first
  have second := sum_le_sum (s := through L a) fun x i =>
    show (neighborsIn A univ x).card ≤ 7 by
      have := h.rows.degree x
      have := (mem_filter.mp (mem_filter.mp i).1).2
      omega
  rw [sum_const,smul_eq_mul,two h ga] at second
  change links A (through L a) univ ≤ 2*7 at second
  unfold total price
  omega

/-- The blanks each meet the first group. The full partner bound
charges the second group and the contacts of the shared double. -/
private theorem blanks (h : Double106.Layout A L) (small : ∀ x, (L x).card ≤ 2)
    (t : (blank L).card = 2) (ne : a ≠ b) (lab : L z = {a,b}) :
    10 ≤ links A (row L a) (blank L) + links A (row L b) (blank L) +
      links A (group L a) (group L b) := by
  have hit := sum_le_sum (s := blank L) fun _ i => h.rows.contact i (h.full a)
  rw [sum_const,smul_eq_mul,mul_one,t] at hit
  change 2 ≤ links A (blank L) (group L a) at hit
  have partner := h.rows.full_price ne lab (h.full b)
  rw [t,h.full] at partner
  have i : z ∈ through L a := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,by rw [lab,card_pair_eq_two_iff.mpr ne]⟩,by rw [lab]; simp⟩
  have cost := links_mono (G := A) (U := blank L) (singleton_subset_iff.mpr i)
  rw [show links A {z} (blank L) = (neighborsIn A (blank L) z).card by
    rw [links,sum_singleton]] at cost
  rw [split_row h small a,split_row h small b,links_flip A (group L a) (blank L),
    links_flip A (group L b) (blank L)]
  omega

/-- In the two through sets the only possible edge is between
the two vertices other than the shared double. -/
private theorem single {X Y : Finset (Fin 34)} (ix : Independent A X) (iy : Independent A Y)
    (u : z ∈ X) (v : z ∈ Y) (nx : X.card = 2) (ny : Y.card = 2) :
    links A X Y ≤ 1 := by
  have zero : (neighborsIn A Y z).card = 0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr fun _ i =>
      iy v (mem_neighbors.mp i).1 (mem_neighbors.mp i).2)
  have line (x) (i : x ∈ X.erase z) : (neighborsIn A Y x).card ≤ 1 := by
    have sub : neighborsIn A Y x ⊆ Y.erase z := by
      intro y j
      refine mem_erase.mpr ⟨?_,(mem_neighbors.mp j).1⟩
      intro eq
      exact ix (mem_erase.mp i).2 (eq.symm ▸ u) (mem_neighbors.mp j).2
    have bound := card_le_card sub
    rwa [card_erase_of_mem v,ny] at bound
  have bound := sum_le_sum line
  rw [sum_const,smul_eq_mul,card_erase_of_mem u,nx] at bound
  rw [links,← add_sum_erase _ _ u,zero,zero_add]
  exact bound

private theorem targets (h : Rows A L) (a b : Mark) :
    links A (row L a) (twice L) ≤
      links A (row L a) (twice L \ (row L a ∪ row L b)) + links A (row L a) (through L b) := by
  let C := twice L \ (row L a ∪ row L b)
  have line (x) (i : x ∈ row L a) :
      (neighborsIn A (twice L) x).card ≤
        (neighborsIn A C x).card + (neighborsIn A (through L b) x).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro y j
    obtain ⟨k,e⟩ := mem_neighbors.mp j
    by_cases m : y ∈ row L b
    · exact mem_union_right _ (mem_neighbors.mpr ⟨mem_filter.mpr ⟨k,(mem_filter.mp m).2⟩,e⟩)
    exact mem_union_left _ (mem_neighbors.mpr ⟨mem_sdiff.mpr
      ⟨k,fun p => h.row_ind a i ((mem_union.mp p).resolve_right m) e⟩,e⟩)
  have count := sum_le_sum line
  rw [sum_add_distrib] at count
  exact count

private theorem cross (h : Double106.Layout A L) (small : ∀ x, (L x).card ≤ 2)
    (ga : Good (graph L) a) (gb : Good (graph L) b) (ne : a ≠ b) (lab : L z = {a,b}) :
    links A (row L a) (through L b) + links A (row L b) (through L a) +
      links A (group L a) (group L b) ≤ price A L a b + 1 := by
  have i : z ∈ twice L := mem_filter.mpr ⟨mem_univ _,by rw [lab,card_pair_eq_two_iff.mpr ne]⟩
  have one := single ((h.rows.row_ind a).subset (through_sub L a))
    ((h.rows.row_ind b).subset (through_sub L b)) (z := z)
    (mem_filter.mpr ⟨i,by rw [lab]; simp⟩) (mem_filter.mpr ⟨i,by rw [lab]; simp⟩)
    (two h ga) (two h gb)
  rw [price,split_row h small a (row L b),links_flip A (group L a) (row L b),
    links_flip A (through L a) (row L b),split_row h small b (group L a),
    links_flip A (group L b) (group L a),links_flip A (through L b) (group L a),
    split_row h small a (through L b)]
  omega

set_option maxHeartbeats 800000 in
/-- Each of the five surviving doubles contributes once per deleted
neighbor and once more if that neighbor is the shared double. -/
theorem upper (h : Double106.Layout A L) (small : ∀ x, (L x).card ≤ 2)
    (t : (blank L).card = 2) (ga : Good (graph L) a) (gb : Good (graph L) b)
    (e : (graph L).Adj a b) (lab : L z = {a,b}) :
    let U := row L a ∪ row L b
    let C := twice L \ U
    total (price A L) a + total (price A L) b ≤
      price A L a b + 83 + links A U C + (neighborsIn A C z).card := by
  let C := twice L \ (row L a ∪ row L b)
  have shared : row L a ∩ row L b = {z} := by
    apply Eq.symm
    refine eq_of_subset_of_card_le (singleton_subset_iff.mpr (by simp [row,lab])) ?_
    rw [card_singleton,LinkedGraph110.overlap h small e.ne,ite_eq_left e]
  have count : links A (row L a ∪ row L b) C + links A (row L a ∩ row L b) C =
      links A (row L a) C + links A (row L b) C := by
    unfold links
    exact sum_union_inter
  rw [shared,show links A {z} C = (neighborsIn A C z).card by rw [links,sum_singleton]] at count
  have left := side h small ga
  have right := side h small gb
  have first := targets h.rows a b
  have second := targets h.rows b a
  rw [union_comm (row L b)] at second
  have fixed := blanks h small t e.ne lab
  have pair := cross h small ga gb e.ne lab
  dsimp only
  unfold C at count
  omega

end Erdos151.Contacts112

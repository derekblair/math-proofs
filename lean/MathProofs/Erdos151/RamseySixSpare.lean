import MathProofs.Erdos151.RamseySixSpareCoverage

/-! At least four closed blanks must have neighbors among themselves.
The remaining two blanks have insufficient places to meet both
degree-six vertices through the triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen TripleBlocks

namespace Spare42

variable {A : SimpleGraph Point} {L : Point → Label} {y z : Point}

theorem Frame.matching (f : Frame A L y z) (c : Covered A L) :
    mass A (blank L) = 6 ∧ links A (freeBlanks A L) (closedSet A L) = 0 := by
  let p := f.data.base
  let F := freeBlanks A L
  let O := closedSet A L
  have sub : F ⊆ blank L := filter_subset _ _
  have dis : Disjoint O F := sdiff_disjoint
  have whole : O ∪ F = blank L := sdiff_union_of_subset sub
  have outer := sum_le_sum (s := O) fun u i => f.internal c (x := u) i
  rw [sum_const,smul_eq_mul,mul_one] at outer
  change O.card ≤ mass A O at outer
  have four : 4 ≤ O.card := f.data.four
  have two : F.card = 2 := f.free
  obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp two
  have iu : u ∈ F := by rw [eq]; simp
  have iv : v ∈ F := by rw [eq]; simp
  have e := free_edge p iu iv ne
  have inner : mass A F = 2 := by
    have cap := LowPairs.mass_bound p.thin.tf F
    rw [two] at cap
    have a := card_pos.mpr (show (neighborsIn A F u).Nonempty from ⟨v,mem_neighbors.mpr ⟨iv,e⟩⟩)
    have b := card_pos.mpr (show (neighborsIn A F v).Nonempty from ⟨u,mem_neighbors.mpr ⟨iu,e.symm⟩⟩)
    have sum : mass A F = (neighborsIn A F u).card + (neighborsIn A F v).card := by
      rw [eq,mass,sum_pair ne]
    omega
  have split := links_join (G := A) dis
  rw [whole,links_flip A O F,inner] at split
  change mass A (blank L) = 6 ∧ links A F O = 0
  by_cases six : mass A (blank L) = 6
  · exact ⟨six,by omega⟩
  have budget := places p
  have small := small_cost p
  rw [f.free] at budget
  obtain ⟨_,even⟩ := mass_even A (blank L)
  have size := three_small p
  have line (a) (i : a ∈ smallMarks L) : 4 ≤ cost A L a := by
    have t := p.line a
    rw [(mem_filter.mp i).2] at t
    unfold cost
    omega
  have low := sum_le_sum line
  rw [sum_const,smul_eq_mul,size] at low
  obtain ⟨a,i,cheap⟩ : ∃ a ∈ smallMarks L, cost A L a ≤ 4 := by
    by_contra! no
    have t := sum_le_sum (s := smallMarks L) fun b j => (show 5 ≤ cost A L b from no b j)
    rw [sum_const,smul_eq_mul,size] at t
    omega
  have both (b) (j : b ∈ smallMarks L) (h : cost A L b ≤ 4) :
      ∀ w ∈ F, 2 ≤ (neighborsIn A (blank L) w).card ∧ (neighborsIn A (group L b) w).card = 0 := by
    obtain ⟨x,m,r,n,d,hx,hr,ax,ar⟩ := four_misses p j h
    have pair : ({x,r} : Finset Point) = F :=
      eq_of_subset_of_card_le (pair_inside m n) (by rw [card_pair_eq_two_iff.mpr d.ne,two])
    intro w k
    rw [← pair,mem_insert,mem_singleton] at k
    rcases k with rfl|rfl
    · exact ⟨hx,ax⟩
    exact ⟨hr,ar⟩
  have high := sum_le_sum (s := F) fun w j => (both a i cheap w j).1
  rw [sum_const,smul_eq_mul,two] at high
  change 2 * 2 ≤ links A F (blank L) at high
  have total := links_split (G := A) (U := F) dis
  rw [whole,links_self,inner] at total
  have all (b) (j : b ∈ smallMarks L) : cost A L b ≤ 4 := by
    by_contra! big
    have t := sum_lt_sum line ⟨b,j,big⟩
    rw [sum_const,smul_eq_mul,size] at t
    omega
  have inc : F ⊆ missesAll A L := fun w k =>
    mem_filter.mpr ⟨sub k,fun b j => (both b j (all b j) w k).2⟩
  have := card_le_card inc
  omega

theorem Frame.impossible (f : Frame A L y z) (c : Covered A L) : False := by
  let p := f.data.base
  obtain ⟨six,none⟩ := f.matching c
  have need := f.contacts c none
  have cap := blank_contact_budget p.toRows (T := triples L)
    (fun w j => by rw [mem_triple.mp j]; decide)
  rw [links_flip A (once L),p.six,six] at cap
  have small := small_cost p
  have size := three_small p
  have line (a) (i : a ∈ smallMarks L) : 5 ≤ cost A L a := by
    have t := p.toRows.matching_line p.six six a
    rw [(mem_filter.mp i).2] at t
    unfold cost
    omega
  have low := sum_le_sum line
  rw [sum_const,smul_eq_mul,size] at low
  have all (a) (i : a ∈ smallMarks L) : cost A L a ≤ 5 := by
    by_contra! big
    have t := sum_lt_sum line ⟨a,i,big⟩
    rw [sum_const,smul_eq_mul,size] at t
    omega
  have inc : freeBlanks A L ⊆ missesAll A L := by
    intro x i
    obtain ⟨w,j,k⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset Point).card < (freeBlanks A L).card by rw [card_singleton,f.free]; decide)
    have e := free_edge p i j (fun n => k (mem_singleton.mpr n.symm))
    exact mem_filter.mpr ⟨(mem_filter.mp i).1,fun a m =>
      matching_miss p six (by rw [f.free]; decide) i j e m (all a m)⟩
  have := card_le_card inc
  have := f.free
  have := places p
  omega

end Spare42

set_option synthInstance.maxSize 2048 in
theorem exclude42 {X : Point → Finset Point} {L : Point → Label}
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (p : SixBudget g.graph L) (m : mass g.graph univ = 254)
    (s : (∑ z, (L z).card) = 42) : False := by
  obtain ⟨size,small⟩ := seven_triples p.toRows m.ge (by omega)
    (by rw [s,p.six,p.count]; decide)
  have data : Spare42.Data g.graph L := ⟨p,p.toRows,m,size,small⟩
  obtain ⟨y,z,ne,l,r⟩ := data.pair
  exact (data.frame ne l r).impossible (Spare42.covered ok g)

end Erdos151.MarkSums.SixBlanks

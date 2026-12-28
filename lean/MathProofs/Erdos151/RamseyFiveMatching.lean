import MathProofs.Erdos151.RamseySixQuad
import MathProofs.Erdos151.RamseyFiveIsolate
import MathProofs.Erdos151.RamseyFiveTripleWeight

/-! Five triples induce a matching. Count each double against the
ends it misses. Attaining the resulting weight threshold requires
at least 129 edges and excludes a repeated pair. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

structure FiveMatching (A : SimpleGraph Point) (L : Point → Label) : Prop where
  budget : SixBudget A L
  five : (triples L).card = 5
  two : (twice L).card = 2
  limit : mass A (triples L) ≤ 4
  light : links A (blank L) (triples L) ≤ 2
  distinct : ∀ d ∈ twice L, ∀ f ∈ twice L, d ≠ f → L d ≠ L f
  need : 36 + 2*links A (blank L) (triples L) ≤
    4*(mass A (triples L) + links A (triples L) (twice L)) + mass A (twice L)

theorem matching_weight40 (p : SixBudget A L) (five : (triples L).card = 5)
    (two : (twice L).card = 2) (small : ∀ z, (L z).card ≤ 3) :
    let w := weighted A (fun z => extra (L z).card)
    mass A (triples L) ≤ 4 ∧ w ≤ 40 ∧
      w = 4*(mass A (triples L) + links A (triples L) (twice L)) + mass A (twice L) := by
  let U := supportOf fun z => extra (L z).card
  have h := p.toRows
  have sub : triples L ⊆ U := triple_support L
  have rest : U \ triples L = twice L := by
    ext z
    have := small z
    simp only [U,supportOf,extra,mem_sdiff,mem_filter,mem_univ,true_and,mem_triple,twice]
    omega
  have split := TripleWalks.split_weight (w := fun z => extra (L z).card) A sub (triple_shape small)
  have part := links_split (G := A) (U := triples L)
    (show Disjoint (U \ triples L) (triples L) from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,rest,links_self,add_comm] at part
  rw [Heavy.restrict_total,rest,part] at split
  have deg := six_matching p two.ge
  have bound := sum_le_sum deg
  rw [sum_const,smul_eq_mul,five] at bound
  change mass A (triples L) ≤ 5*1 at bound
  obtain ⟨_,even⟩ := mass_even A (triples L)
  have cap := LowPairs.mass_bound h.thin.tf (twice L)
  rw [two] at cap
  refine ⟨by omega,?_,split⟩
  by_cases edge : mass A (twice L) = 0
  · have each (z) (_ : z ∈ twice L) :
        2*(neighborsIn A (triples L) z).card + mass A (triples L) ≤ 10 := by
      have := TripleWalks.missed_ends h.thin.tf deg z
      have := card_le_card (show neighborsIn A (triples L) z ⊆ triples L from filter_subset _ _)
      omega
    have cost := sum_le_sum each
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,two] at cost
    change 2*links A (twice L) (triples L) + 2*mass A (triples L) ≤ 2*10 at cost
    rw [links_flip] at cost
    omega
  have := TripleWalks.adjacent_doubles h.thin.tf two edge (triples L)
  omega

private theorem six_double_rows (p : SixBudget A L) (high : 4 ≤ links A (blank L) (twice L)) :
    48 ≤ (∑ a, links A (blank L) (row L a)) + blankLoad A L := by
  let n := fun z => (neighborsIn A (blank L) z).card
  have each (z : Point) (_ : z ∈ univ) :
      (if z ∈ once L then n z else 0) + (if z ∈ twice L then 3*n z else 0) ≤
        n z * (L z).card + n z * extra (L z).card := by
    by_cases one : z ∈ once L
    · have out : z ∉ twice L := by simp [twice,mem_once.mp one]
      rw [if_pos one,if_neg out,mem_once.mp one,mul_one]
      omega
    rw [if_neg one]
    split
    next two =>
      rw [show (L z).card = 2 from (mem_filter.mp two).2,show extra 2 = 1 by rfl]
      omega
    exact Nat.zero_le _
  have total := sum_le_sum each
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum] at total
  have cost := private_cost_six p.toRows p.six
  rw [p.count] at cost
  rw [links_flip] at high
  rw [row_contacts,TripleWalks.by_middle]
  unfold links at cost high
  unfold n at total
  unfold blankLoad
  omega

theorem five_matching (p : SixBudget A L) (s : (∑ z, (L z).card) = 40)
    (ledger : SixLedger A L) : FiveMatching A L := by
  have h := p.toRows
  have small := six_small p s ledger
  have five : (triples L).card = 5 := by
    have := count_triples small
    rw [p.six,p.count,s] at this
    omega
  have two : (twice L).card = 2 := by
    have zero : quads L = ∅ := eq_empty_iff_forall_notMem.mpr fun z i => by
      have := (mem_filter.mp i).2
      have := small z
      omega
    have := exact_doubles h
    rw [p.six,p.count,s,zero,card_empty] at this
    omega
  obtain ⟨bound,cap,split⟩ := matching_weight40 p five two small
  have dense : 258 ≤ mass A univ := by
    obtain ⟨_,even⟩ := mass_even A univ
    by_contra! low
    have := six_sparse_cost p s ledger (by omega)
    omega
  have paid := five_isolate h dense five two (six_matching p two.ge)
  have := sum_le_sum_of_subset (f := extraCost A L) (subset_univ (triples L))
  have := outer_gain h
  have gain : 8 ≤ gains A L := by omega
  have := triple_load A L
  have := ledger.1
  refine ⟨p,five,two,bound,by omega,?_,by omega⟩
  intro d i f j ne eq
  obtain ⟨a,b,diff,lab⟩ := card_eq_two.mp (mem_filter.mp i).2
  have cost := h.repeated_pair diff ne lab (eq.symm.trans lab)
  rw [p.six] at cost
  have := p.low a
  have := p.low b
  have high : 4 ≤ links A (blank L) (twice L) := by
    have sub : ({d,f} : Finset Point) ⊆ twice L :=
      insert_subset i (singleton_subset_iff.mpr j)
    have le := links_mono (G := A) (U := blank L) sub
    rw [links_flip A (twice L),links,sum_pair ne] at le
    omega
  have := six_double_rows p high
  have := ledger.2
  omega

end Erdos151.MarkSums.TripleBlocks

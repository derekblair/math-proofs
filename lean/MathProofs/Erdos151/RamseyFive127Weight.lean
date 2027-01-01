import MathProofs.Erdos151.RamseyFive127Spare

/-! With six positive vertices and six units above the double
baseline, a quad leaves a single double. With no quad the number
of links out of the triples is even. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five127
open Frozen TripleBlocks Heavy

variable {A : SimpleGraph Point} {L : Point → Label} {V : Finset Point}

private theorem remove_quad (h : Rows A L) (few : (quads L).card ≤ 1)
    (eq : V = (supportOf fun z => extra (L z).card) \ quads L)
    (single : (V \ triples L).card ≤ 1) :
    weighted A (fun z => extra (L z).card) ≤
      total A (fun z => extra (L z).card) V V + 6*(quads L).card := by
  let w := fun z => extra (L z).card
  let U := supportOf w
  rw [← restrict_total]
  change total A w U U ≤ total A w V V + _
  change V = U \ quads L at eq
  by_cases empty : quads L = ∅
  · simp [eq,empty]
  obtain ⟨x,i⟩ := nonempty_iff_ne_empty.mpr empty
  have one := eq_of_subset_of_card_le (singleton_subset_iff.mpr i) (by rw [card_singleton]; exact few)
  have val : w x = 3 := by simp [w,extra,(mem_filter.mp i).2]
  have u : x ∈ U := mem_filter.mpr ⟨mem_univ _,show 0 < w x by omega⟩
  have same : insert x V = U := by
    have er : V = U.erase x := by ext z; simp [eq,← one,and_comm]
    rw [er,insert_erase u]
  have two (z) (j : z ∈ neighborsIn A V x) : (L z).card = 2 := by
    obtain ⟨r,e⟩ := mem_neighbors.mp j
    rw [eq] at r
    have pos : 0 < (L z).card - 1 := (mem_filter.mp (mem_sdiff.mp r).1).2
    have := quad_neighbor h i (y := z) (mem_neighbors.mpr ⟨mem_univ _,e⟩)
    omega
  have hit : (neighborsIn A V x).card ≤ 1 := by
    refine (card_le_card ?_).trans single
    intro z j
    exact mem_sdiff.mpr ⟨(mem_neighbors.mp j).1,by simp [mem_triple,two z j]⟩
  have unit (z) (j : z ∈ neighborsIn A V x) : w z = 1 := by simp [w,extra,two z j]
  have out : x ∉ V := by rw [eq]; exact fun j => (mem_sdiff.mp j).2 i
  have add := LowPairs.total_add (A := A) (w := w) out
  rw [same,val,load,sum_congr rfl unit,sum_const,smul_eq_mul,mul_one] at add
  have := card_pos.mpr ⟨x,i⟩
  omega

set_option maxHeartbeats 800000 in
theorem upper (h : Rows A L) (m : mass A univ = 254)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ x, (L x).card) = 41) :
    weighted A (fun z => extra (L z).card) ≤ 32 + 6*(quads L).card ∧
    (blankLoad A L < 6 → weighted A (fun z => extra (L z).card) ≤ 24 + 6*(quads L).card) := by
  obtain ⟨few,size⟩ := counts h m t p s
  let U := supportOf fun z => extra (L z).card
  let V := U \ quads L
  have inc : quads L ⊆ U := by
    intro z i
    exact mem_filter.mpr ⟨mem_univ _,by simp [extra,(mem_filter.mp i).2]⟩
  have sub : triples L ⊆ V := by
    intro z i
    exact mem_sdiff.mpr ⟨triple_support L i,by simp [quads,mem_triple.mp i]⟩
  have rest : (V \ triples L).card = (quads L).card := by
    have all : U.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
    have v : V.card + (quads L).card = U.card := card_sdiff_add_card_eq_card inc
    have := card_sdiff_add_card_eq_card sub
    omega
  have single : (V \ triples L).card ≤ 1 := rest.le.trans few
  have cap := remove_quad h few (V := V) rfl single
  have split := TripleWalks.split_weight (w := fun z => extra (L z).card) A sub (by
    intro z i
    obtain ⟨u,n⟩ := mem_sdiff.mp i
    have pos : 0 < (L z).card - 1 := (mem_filter.mp u).2
    have ne : (L z).card ≠ 4 := fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩)
    have := min_five h.thin z
    have := h.degree z
    simp only [extra,mem_triple]
    split <;> omega)
  rw [split] at cap
  have mass0 := LowPairs.mass_bound h.thin.tf (V \ triples L)
  rw [sq] at mass0
  have := Nat.mul_le_mul single single
  constructor
  · have contacts := few_contacts h (.inl ⟨t,p⟩)
    have bound := TripleWalks.degree_sum (A := A) (k := 3+(quads L).card) sub single
      (by omega) (by omega) (fun a i b j e => by
        have := edge_extension h.thin.tf sub e
        have := edge_degrees h (by omega) (by omega) i j e
        omega)
    by_cases zero : (quads L).card = 0
    · have same : triples L = V := eq_of_subset_of_card_le sub (by
        have := card_sdiff_add_card_eq_card sub
        omega)
      rw [zero] at bound
      have even : ∃ n : ℕ, links A (triples L) V = 2*n := by
        rw [← same,links_self]
        exact mass_even A (triples L)
      obtain ⟨_,parity⟩ := even
      omega
    rw [show (quads L).card = 1 by omega] at bound
    omega
  intro light
  have bound := TripleWalks.degree_sum (A := A) (k := 2+(quads L).card) sub single
    (by omega) (by omega) (fun a i b j e => by
      have := edge_extension h.thin.tf sub e
      have := light_degree h (by omega) (by omega) light _ i
      have := light_degree h (by omega) (by omega) light _ j
      omega)
  rcases (show (quads L).card = 0 ∨ (quads L).card = 1 by omega) with q|q <;>
    rw [q] at bound <;> omega

end Erdos151.MarkSums.Five127

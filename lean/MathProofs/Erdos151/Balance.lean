import MathProofs.Erdos151.HighMarks

/-! Derive the three local inputs to charge conservation and exclude
the last high edge in a balanced core. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {b v a x : V}

theorem Tight.middle (t : Tight G F) (h : v ∈ marks F b 4) (m : x ∈ shared F b v)
    (d : deficit F b ≤ 0) (n : x ∉ marks F b 2) : codegree F b x = 3 := by
  have bx := (mem_shared.mp m).1
  have lo : codegree F b x ≠ 2 := fun e => n ((mem_marks F).mpr ⟨bx,e⟩)
  have hi : codegree F b x ≠ 4 := by
    intro e
    obtain ⟨u,w⟩ := t.close_high h ((mem_marks F).mpr ⟨bx,e⟩) (mem_shared.mp m).2
    unfold deficit at d
    omega
  have := t.range bx
  omega

theorem Tight.receiver (t : Tight G F) (h : v ∈ marks F b 4) (d : deficit F b < 0) :
    (marks F v 4).card < deficit F v := by
  have k := mark_symm F h
  let Z := zone F v b
  let X := shared F b v
  let f := neighborsIn F Z
  have dis : (↑X : Set V).PairwiseDisjoint f := by
    intro i mi j mj ne
    apply disjoint_left.mpr
    intro z u w
    have no (a) : a ∉ marks F b 2 := by rw [card_eq_zero.mp (t.source d).2]; simp
    obtain ⟨zm,iz⟩ := mem_neighbors.mp u
    obtain ⟨zb,vz,_⟩ := mem_zone.mp zm
    exact t.no_overlap h mi mj ne (t.middle h mi d.le (no _))
      (t.middle h mj d.le (no _)) vz iz (mem_neighbors.mp w).2 zb
  have sub : X.biUnion f ⊆ Z := by
    intro z m
    obtain ⟨i,_,a⟩ := mem_biUnion.mp m
    exact (mem_neighbors.mp a).1
  have bound := card_le_card sub
  rw [card_biUnion dis] at bound
  have low (i) (m : i ∈ X) : 1 ≤ (f i).card :=
    t.min_rows k (by rw [shared_comm]; exact m)
  have n := sum_le_sum low
  have sz : X.card = 4 := four_shared h
  rw [sum_const,smul_eq_mul,sz] at n
  have lo : 4 ≤ (zone F v b).card := n.trans bound
  have strong : 3 ≤ (marks F v 2).card := by
    have each (i) (m : i ∈ X) :
        2 ≤ (f i).card + if i ∈ marks F v 2 then 1 else 0 := by
      have r : (f i).card + 1 = codegree F v i :=
        t.rows k (by rw [shared_comm]; exact m)
      have := low i m
      simp only [mem_marks,(mem_shared.mp m).2,true_and]
      split <;> omega
    have sum := sum_le_sum each
    rw [sum_const,smul_eq_mul,sz,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at sum
    have inc : X.filter (· ∈ marks F v 2) ⊆ marks F v 2 := fun _ m => (mem_filter.mp m).2
    have cnt := card_le_card inc
    have u : Z.card ≤ 5 := (t.zsize k).2
    omega
  unfold deficit
  rcases t.types k with q|⟨q,r⟩|⟨_,q,_⟩ <;> omega

theorem Tight.capacity (t : Tight G F) (v : V) (pos : 0 < received F v) :
    received F v < deficit F v := by
  let S := univ.filter fun b => deficit F b < 0 ∧ v ∈ marks F b 4
  have eq : received F v = S.card := by
    simp [received,S]
  rw [eq] at pos ⊢
  obtain ⟨b,m⟩ := card_pos.mp (show S.card > 0 by omega)
  obtain ⟨d,h⟩ := (mem_filter.mp m).2
  have sub : S ⊆ marks F v 4 := fun _ r => mark_symm F (mem_filter.mp r).2.2
  have le := card_le_card sub
  have := t.receiver h d
  omega

theorem Tight.link_even (t : Tight G F) (b : V) (bal : deficit F b = 0) :
    ∃ k : ℕ, 3 * (N F b).card = 2 * k := by
  let _ := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let L := N F b
  have total := edge_count_twice (inside F L)
  have h (x : V) : (neighborsIn (inside F L) univ x).card =
      if x ∈ L then codegree F b x else 0 := by
    by_cases m : x ∈ L
    · rw [ite_eq_left m,← link_degree]
      congr 1
      ext i
      change _ ↔ i ∈ neighborsIn F L x
      simp [mem_neighbors,inside,m,and_comm]
    · simp [neighborsIn,inside,m]
  simp_rw [h] at total
  rw [← sum_filter,filter_mem_eq_inter,univ_inter] at total
  have net := deficit_eq F b (fun _ e => t.range e)
  rw [bal,sum_sub_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum] at net
  change (0 : ℤ) = -((↑(∑ x ∈ L, codegree F b x) : ℤ) - ↑L.card * 3) at net
  rw [total] at net
  change ∃ k : ℕ, 3 * L.card = 2 * k
  exact ⟨(edgesAsc (inside F L)).card,by omega⟩

theorem Tight.lows (t : Tight G F) (h : v ∈ marks F b 4) (bal : deficit F b = 0) :
    (marks F b 2).card = 2 ∧ marks F b 2 ⊆ shared F b v ∧
      ∃ z ∈ zone F b v, marks F b 2 ⊆ N F z := by
  have same : (marks F b 2).card = (marks F b 4).card := by unfold deficit at bal; omega
  rcases t.types h with a | ⟨a,r⟩ | ⟨a,_,z,m,S,s,n,l,q⟩
  · have u := t.odd_zone h a (by omega)
    have vmem : v ∈ N F b \ N F v := mem_sdiff.mpr
      ⟨mem_N.mpr ((mem_marks F).mp h).1,fun g => (mem_N.mp g).ne rfl⟩
    change ((N F b \ N F v).erase v).card = 4 at u
    rw [card_erase_of_mem vmem] at u
    have p := card_sdiff_add_card_inter (N F b) (N F v)
    rw [show (N F b ∩ N F v).card = 4 from four_shared h] at p
    obtain ⟨k,eq⟩ := t.link_even b bal
    omega
  · omega
  have eq := eq_of_subset_of_card_le l (by omega)
  rw [← eq]
  exact ⟨n,s,z,m,q⟩

theorem Tight.pair (t : Tight G F) (bal : ∀ b, deficit F b = 0) : PairingRule F := by
  intro b v h
  obtain ⟨_,s,_⟩ := t.lows h (bal b)
  refine ⟨?_,fun _ u _ w e => t.ind ((mem_marks F).mp h).1 (s u) (s w) (t.core.1 e)⟩
  by_contra! bad
  obtain ⟨n,r,z,m,k⟩ := t.lows (mark_symm F h) (bal v)
  rw [shared_comm] at r
  obtain ⟨a,ha,c,hc,ne⟩ := one_lt_card.mp (show 1 < (marks F v 2).card by omega)
  have mid (i) (hi : i ∈ marks F v 2) := t.middle h (r hi) (bal b).le (fun u => bad i u hi)
  exact t.no_overlap h (r ha) (r hc) ne (mid a ha) (mid c hc)
    (mem_zone.mp m).2.1 (mem_N.mp (k ha)).symm (mem_N.mp (k hc)).symm (mem_zone.mp m).1

theorem Tight.impossible (t : Tight G F) : False := by
  obtain ⟨x,y,e,big⟩ := t.core.high t.hk t.bd
  have d := (t.range e).2
  exact mixed_impossible F
    ⟨⟨x,y,(mem_marks F).mpr ⟨e,by omega⟩⟩,fun _ _ a => t.range a,
      t.core.mean,fun _ n => (t.source n).1,t.capacity,t.pair⟩

end Erdos151

import MathProofs.Erdos151.Zone

/-! Count incidences between the four common vertices and their zone. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {b v a x : V}

theorem four_shared (h : v ∈ marks F b 4) :
    (shared F b v).card = 4 := by
  rw [shared_size,((mem_marks F).mp h).2]

theorem parts (v : V)
    (m : x ∈ N F b) : x = v ∨ x ∈ shared F b v ∨ x ∈ zone F b v := by
  rw [mem_shared,mem_zone]
  have := mem_N.mp m
  by_cases e : x = v
  · exact .inl e
  by_cases q : F.Adj v x
  · exact .inr (.inl ⟨this,q⟩)
  · exact .inr (.inr ⟨e,this,q⟩)

theorem Tight.rows (t : Tight G F) (h : v ∈ marks F b 4) (m : a ∈ shared F b v) :
    (neighborsIn F (zone F b v) a).card + 1 = codegree F b a := by
  have e := ((mem_marks F).mp h).1
  have eq : insert v (neighborsIn F (zone F b v) a) = shared F b a := by
    ext i
    rw [mem_insert,mem_neighbors,mem_shared]
    constructor
    · rintro (rfl|⟨im,ai⟩)
      · exact ⟨e,(mem_shared.mp m).2.symm⟩
      · exact ⟨(mem_zone.mp im).2.1,ai⟩
    · rintro ⟨bi,ai⟩
      rcases parts v (mem_N.mpr bi) with rfl|q|q
      · exact .inl rfl
      · exact (t.ind e m q (t.core.1 ai)).elim
      · exact .inr ⟨q,ai⟩
  rw [← shared_size,← eq,card_insert_of_notMem (fun q =>
    (mem_zone.mp (mem_neighbors.mp q).1).1 rfl)]

theorem Tight.min_rows (t : Tight G F) (h : v ∈ marks F b 4) (m : a ∈ shared F b v) :
    1 ≤ (neighborsIn F (zone F b v) a).card := by
  have := t.rows h m
  have := t.core.codegree_two (mem_shared.mp m).1
  omega

theorem Tight.many_rows (t : Tight G F) (h : v ∈ marks F b 4)
    (few : (marks F b 2).card ≤ 1) :
    7 ≤ ∑ x ∈ shared F b v, (neighborsIn F (zone F b v) x).card := by
  have each (x) (m : x ∈ shared F b v) :
      2 ≤ (neighborsIn F (zone F b v) x).card + if x ∈ marks F b 2 then 1 else 0 := by
    have := t.rows h m
    have := t.min_rows h m
    simp only [mem_marks,(mem_shared.mp m).1,true_and]
    split <;> omega
  have n := sum_le_sum each
  rw [sum_const,smul_eq_mul,four_shared h,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at n
  have s : ((shared F b v).filter (· ∈ marks F b 2)).card ≤ 1 :=
    (card_le_card (show (shared F b v).filter (· ∈ marks F b 2) ⊆ marks F b 2 from
      fun _ m => (mem_filter.mp m).2)).trans few
  omega

omit [Fintype V] in
theorem incidence_flip (F : SimpleGraph V) (X Y : Finset V) :
    ∑ x ∈ X, (neighborsIn F Y x).card = ∑ y ∈ Y, (neighborsIn F X y).card := by
  simp only [neighborsIn,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [F.adj_comm]

theorem column (b v x : V)
    {Q : SimpleGraph V} (sub : F ≤ Q) :
    (neighborsIn F (shared F b v) x).card + (neighborsIn Q (zone F b v) x).card ≤
      codegree Q b x := by
  have dis : Disjoint (neighborsIn F (shared F b v) x) (neighborsIn Q (zone F b v) x) := by
    apply disjoint_left.mpr
    intro i l r
    exact (mem_zone.mp (mem_neighbors.mp r).1).2.2 (mem_shared.mp (mem_neighbors.mp l).1).2
  rw [← card_union_of_disjoint dis,← shared_size]
  apply card_le_card
  apply union_subset
  · exact fun _ u => mem_shared.mpr ⟨sub (mem_shared.mp (mem_neighbors.mp u).1).1,
      sub (mem_neighbors.mp u).2⟩
  · exact fun _ u => mem_shared.mpr ⟨sub (mem_zone.mp (mem_neighbors.mp u).1).2.1,
      (mem_neighbors.mp u).2⟩

theorem Tight.internal (t : Tight G F) (h : v ∈ marks F b 4) :
    4 ≤ ∑ x ∈ zone F b v, (neighborsIn F (zone F b v) x).card := by
  let Z := zone F b v
  have e := ((mem_marks F).mp h).1
  obtain ⟨A,B,q⟩ := t.core.smaller (inside_le (R := univ.erase b)) e
    (fun g => notMem_erase _ _ g.2.1)
  have edge {X Y} (r : GoodOn (inside F (univ.erase b)) univ X Y) :
      ∃ i ∈ Z, ∃ j ∈ Z, X.Adj i j := by
    by_contra none
    have I : Independent X Z := fun i j hi hj u => none ⟨i,hi,j,hj,u⟩
    have sub : N F b \ insert v Z ⊆ shared F b v := by
      intro z m
      obtain ⟨k,n⟩ := mem_sdiff.mp m
      rcases parts v k with eq|u|u
      · exact (n (mem_insert.mpr (.inl eq))).elim
      · exact u
      · exact (n (mem_insert_of_mem u)).elim
    exact t.core.no_split r
      (I.insert_of (b := v) fun i hi g => (mem_zone.mp hi).2.2 (r.red g).1)
      (((t.ind e).subset sub).subgraph ((r.blue.trans inside_le).trans t.core.1))
  obtain ⟨i,hi,j,hj,ij⟩ := edge q
  obtain ⟨k,hk,l,hl,kl⟩ := edge q.flip
  let R := (Z ×ˢ Z).filter fun r => F.Adj r.1 r.2
  have E : R.card = ∑ x ∈ Z, (neighborsIn F Z x).card := by
    simp only [R,neighborsIn,card_filter,sum_product]
  have dis : Disjoint ({(i,j),(j,i)} : Finset (V × V)) {(k,l),(l,k)} := by
    have off := q.disjoint (mem_univ i) (mem_univ j) ij
    have off' := q.disjoint (mem_univ j) (mem_univ i) ij.symm
    have rev := kl.symm
    apply disjoint_left.mpr
    rintro ⟨a,c⟩ m n
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at m n
    grind
  have sub : {(i,j),(j,i)} ∪ ({(k,l),(l,k)} : Finset (V × V)) ⊆ R := by
    have u := (q.red ij).1
    have r := (q.blue kl).1
    simp only [union_subset_iff,insert_subset_iff,singleton_subset_iff,R,mem_filter,mem_product]
    exact ⟨⟨⟨⟨hi,hj⟩,u⟩,⟨⟨hj,hi⟩,u.symm⟩⟩,⟨⟨⟨hk,hl⟩,r⟩,⟨⟨hl,hk⟩,r.symm⟩⟩⟩
  have s := card_le_card sub
  rw [card_union_of_disjoint dis,card_pair_eq_two_iff.mpr (by simp [ij.ne]),
    card_pair_eq_two_iff.mpr (by simp [kl.ne]),E] at s
  exact s

theorem Tight.odd_zone (t : Tight G F) (h : v ∈ marks F b 4)
    (one : (marks F b 4).card = 1) (few : (marks F b 2).card ≤ 1) :
    (zone F b v).card = 4 := by
  let Z := zone F b v
  let X := shared F b v
  have many : 7 ≤ ∑ z ∈ Z, (neighborsIn F X z).card := by
    rw [incidence_flip]
    exact t.many_rows h few
  have n : 3 ≤ Z.card ∧ Z.card ≤ 5 := t.zsize h
  change Z.card = 4
  by_contra no
  by_cases small : Z.card = 3
  · have le (z) (m : z ∈ Z) : (neighborsIn F X z).card + (neighborsIn F Z z).card ≤ 3 := by
      have cap := (t.range (mem_zone.mp m).2.1).2
      have ne : codegree F b z ≠ 4 := fun d => by
        have pos := one_lt_card.mpr ⟨z,(mem_marks F).mpr ⟨(mem_zone.mp m).2.1,d⟩,
          v,h,(mem_zone.mp m).1⟩
        omega
      exact (column b v z le_rfl).trans (by omega)
    have k := sum_le_sum le
    rw [sum_add_distrib,sum_const,smul_eq_mul,small] at k
    have u : 4 ≤ ∑ z ∈ Z, (neighborsIn F Z z).card := t.internal h
    omega
  have five : Z.card = 5 := by omega
  have le (z) (m : z ∈ Z) : (neighborsIn F X z).card ≤ 1 := by
    have cap : codegree G b z ≤ 3 := by
      by_contra! d
      have u : Z.card = 3 := t.zsmall h m d
      omega
    let D := neighborsIn G Z z
    let S := (Z \ D).erase z
    have minD : 2 ≤ D.card := by
      by_contra! low
      have sub : D ⊆ Z := filter_subset _ _
      have miss : z ∈ Z \ D := mem_sdiff.mpr ⟨m,fun q => (mem_neighbors.mp q).2.ne rfl⟩
      have big : 3 ≤ S.card := by
        unfold S
        rw [card_erase_of_mem miss,card_sdiff_of_subset sub]
        omega
      have g : S ⊆ Z := (erase_subset _ _).trans sdiff_subset
      have sub' : S ⊆ N G b := fun _ r => mem_N.mpr (t.core.1 (mem_zone.mp (g r)).2.1)
      have tf := (neighborhood_free G t.hk univ b).1
      obtain ⟨J,j,sz,ij⟩ := pair_of_three (G := G) (R := S)
        (fun _ _ _ u w r => tf (sub' u) (sub' w) (sub' r)) big
      have bound := t.no_three h (insert_subset m (j.trans g))
        (ij.insert_of (b := z) fun i hi e => (mem_sdiff.mp (mem_erase.mp (j hi)).2).2
          (mem_neighbors.mpr ⟨g (j hi),e⟩))
      rw [card_insert_of_notMem (fun q => (mem_erase.mp (j q)).1 rfl),sz] at bound
      omega
    have p : (neighborsIn F X z).card + D.card ≤ codegree G b z := column b v z t.core.1
    omega
  have k := sum_le_sum le
  rw [sum_const,smul_eq_mul,five] at k
  omega

end Erdos151

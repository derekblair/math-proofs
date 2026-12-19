import MathProofs.Erdos151.Incidence

/-! The high marks of a link can be analyzed without enumerating links.
Adjacent highs force six lows. Nonadjacent highs leave a three-vertex
zone and force at least two lows among the four shared vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {b v x y a z : V}

theorem Tight.force_low (t : Tight G F) (h : v ∈ marks F b 4) (k : x ∈ marks F b 4)
    (vx : F.Adj v x) : (shared F b v).erase x ⊆ marks F b 2 := by
  intro i m
  obtain ⟨ix,u⟩ := mem_erase.mp m
  have bi := (mem_shared.mp u).1
  have d := t.high_neighbors h u (mem_shared.mpr ⟨((mem_marks F).mp k).1,vx⟩) ix
  rw [t.ambient k] at d
  have := t.core.host_codegree b i
  have := t.core.codegree_two bi
  exact (mem_marks F).mpr ⟨bi,by omega⟩

theorem Tight.close_high (t : Tight G F) (h : v ∈ marks F b 4) (k : x ∈ marks F b 4)
    (vx : F.Adj v x) :
    (marks F b 4).card = 2 ∧ 6 ≤ (marks F b 2).card := by
  let J := (shared F b v).erase x
  let K := (shared F b x).erase v
  have lowJ : J ⊆ marks F b 2 := t.force_low h k vx
  have lowK : K ⊆ marks F b 2 := t.force_low k h vx.symm
  have nj : J.card = 3 := by
    unfold J
    rw [card_erase_of_mem (mem_shared.mpr ⟨((mem_marks F).mp k).1,vx⟩),four_shared h]
  have nk : K.card = 3 := by
    unfold K
    rw [card_erase_of_mem (mem_shared.mpr ⟨((mem_marks F).mp h).1,vx.symm⟩),four_shared k]
  have sub : K ⊆ zone F b v := by
    intro i m
    obtain ⟨iv,mi⟩ := mem_erase.mp m
    obtain ⟨bi,_⟩ := mem_shared.mp mi
    exact mem_zone.mpr ⟨iv,bi,fun vi => t.ind ((mem_marks F).mp k).1
      (mem_shared.mpr ⟨((mem_marks F).mp h).1,vx.symm⟩) mi (t.core.1 vi)⟩
  have dis : Disjoint J K := disjoint_left.mpr fun _ j l =>
    (mem_zone.mp (sub l)).2.2 (mem_shared.mp (mem_erase.mp j).2).2
  have size := card_le_card (union_subset lowJ lowK)
  rw [card_union_of_disjoint dis,nj,nk] at size
  refine ⟨?_,size⟩
  have eq : marks F b 4 = {v,x} := by
    apply Subset.antisymm _ (insert_subset h (singleton_subset_iff.mpr k))
    intro i hi
    by_contra bad
    have ne := not_or.mp (mt mem_insert.mpr bad)
    have no (m : i ∈ marks F b 2) : False := by
      have := ((mem_marks F).mp m).2
      have := ((mem_marks F).mp hi).2
      omega
    rcases parts v (mem_N.mpr ((mem_marks F).mp hi).1) with e|m|m
    · exact ne.1 e
    · exact no (lowJ (mem_erase.mpr ⟨fun e => ne.2 (mem_singleton.mpr e),m⟩))
    · have n := t.zsmall h m (t.ambient hi).ge
      have eq := eq_of_subset_of_card_le sub (n.le.trans nk.ge)
      exact no (lowK (eq.symm ▸ m))
  rw [eq,card_pair_eq_two_iff.mpr vx.ne]

theorem Tight.far_high (t : Tight G F) (h : v ∈ marks F b 4) (k : z ∈ marks F b 4)
    (m : z ∈ zone F b v) :
    (marks F b 4).card = 2 ∧ (zone F b v).card = 3 ∧
      ∃ S ⊆ shared F b v, S.card = 2 ∧ S ⊆ marks F b 2 ∧ S ⊆ N F z := by
  let Z := zone F b v
  have small : Z.card = 3 := t.zsmall h m (t.ambient k).ge
  have all {i} (im : i ∈ Z) (iz : i ≠ z) : F.Adj z i := by
    have bi := (mem_zone.mp im).2.1
    by_contra no
    have u := mem_zone.mpr ⟨iz,bi,no⟩
    rw [t.zpool k] at u
    exact (mem_pool.mp u).2.2 (t.zuniversal h m (t.ambient k).ge im iz.symm)
  have vz := (mem_zone.mp m).2.2
  have bv := ((mem_marks F).mp h).1
  have bz := ((mem_marks F).mp k).1
  have low : shared F b v ∩ shared F b z ⊆ marks F b 2 := by
    intro i hi
    obtain ⟨l,r⟩ := mem_inter.mp hi
    obtain ⟨bi,_⟩ := mem_shared.mp l
    have sub : shared F b i ⊆ {v,z} := by
      intro j hj
      obtain ⟨bj,ij⟩ := mem_shared.mp hj
      rcases parts v (mem_N.mpr bj) with eq|x|x
      · exact mem_insert.mpr (.inl eq)
      · exact (t.ind bv l x (t.core.1 ij)).elim
      · by_cases e : j = z
        · exact mem_insert_of_mem (mem_singleton.mpr e)
        exact (t.ind bz r (mem_shared.mpr ⟨bj,all x e⟩) (t.core.1 ij)).elim
    have upper := (card_le_card sub).trans card_le_two
    rw [shared_size] at upper
    exact (mem_marks F).mpr ⟨bi,le_antisymm upper (t.core.codegree_two bi)⟩
  have cut : shared F b z \ shared F b v ⊆ Z.erase z := by
    intro i hi
    obtain ⟨u,n⟩ := mem_sdiff.mp hi
    obtain ⟨bi,zi⟩ := mem_shared.mp u
    refine mem_erase.mpr ⟨zi.ne.symm,mem_zone.mpr ⟨?_,bi,?_⟩⟩
    · exact fun eq => vz (eq ▸ zi.symm)
    · exact fun e => n (mem_shared.mpr ⟨bi,e⟩)
  have n := card_le_card cut
  rw [card_erase_of_mem m,small] at n
  have q := card_sdiff_add_card_inter (shared F b z) (shared F b v)
  rw [four_shared k,inter_comm] at q
  obtain ⟨S,s,sz⟩ := exists_subset_card_eq
    (show 2 ≤ (shared F b v ∩ shared F b z).card by omega)
  have high : marks F b 4 ⊆ {v,z} := by
    intro i hi
    have bi := ((mem_marks F).mp hi).1
    by_contra no
    have iv : i ≠ v := fun e => no (mem_insert.mpr (.inl e))
    have iz : i ≠ z := fun e => no (mem_insert_of_mem (mem_singleton.mpr e))
    have vi : ¬ F.Adj v i := by
      intro e
      have u := (t.close_high h hi e).1
      have r := triple_in h k hi (mem_zone.mp m).1.symm iv.symm iz.symm
      omega
    have im := mem_zone.mpr ⟨iv,bi,vi⟩
    have u := (t.close_high k hi (all im iz)).1
    have r := triple_in h k hi (mem_zone.mp m).1.symm iv.symm iz.symm
    omega
  have eq := Subset.antisymm high (insert_subset h (singleton_subset_iff.mpr k))
  exact ⟨by rw [eq,card_pair_eq_two_iff.mpr (mem_zone.mp m).1.symm],small,
    S,s.trans inter_subset_left,sz,s.trans low,
    fun _ i => (mem_inter.mp (mem_inter.mp (s i)).2).2⟩

theorem Tight.types (t : Tight G F) (h : v ∈ marks F b 4) :
    (marks F b 4).card = 1 ∨ ((marks F b 4).card = 2 ∧ 6 ≤ (marks F b 2).card) ∨
      ((marks F b 4).card = 2 ∧ (zone F b v).card = 3 ∧
        ∃ z ∈ zone F b v, ∃ S ⊆ shared F b v, S.card = 2 ∧ S ⊆ marks F b 2 ∧ S ⊆ N F z) := by
  by_cases one : (marks F b 4).card = 1
  · exact .inl one
  obtain ⟨z,k,ne⟩ := exists_mem_ne (show 1 < (marks F b 4).card by
    have := card_pos.mpr ⟨_,h⟩
    omega) v
  by_cases e : F.Adj v z
  · exact .inr (.inl (t.close_high h k e))
  have m := mem_zone.mpr ⟨ne,((mem_marks F).mp k).1,e⟩
  obtain ⟨a,b',c⟩ := t.far_high h k m
  exact .inr (.inr ⟨a,b',z,m,c⟩)

theorem Tight.source (t : Tight G F) (d : deficit F b < 0) :
    (marks F b 4).card = 1 ∧ (marks F b 2).card = 0 := by
  unfold deficit at d
  obtain ⟨i,h⟩ := card_pos.mp (show 0 < (marks F b 4).card by omega)
  rcases t.types h with a | ⟨a,n⟩ | ⟨a,_,_,_,_,_,sz,l,_⟩
  · omega
  · omega
  · have := card_le_card l
    omega

end Erdos151

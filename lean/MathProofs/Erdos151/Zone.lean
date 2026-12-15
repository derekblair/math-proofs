import MathProofs.Erdos151.Star

/-! Around a high mark v in the link at b, partition the other marks
into four common neighbors and a zone of size three to five. -/

noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {b v x y a c z : V}

def zone (F : SimpleGraph V) (b v : V) := pool F F univ b v

theorem mem_pool : x ∈ pool G F univ b v ↔ x ≠ v ∧ F.Adj b x ∧ ¬ G.Adj v x := by
  simp [pool,mem_neighbors]
theorem mem_zone : x ∈ zone F b v ↔ x ≠ v ∧ F.Adj b x ∧ ¬ F.Adj v x := mem_pool

theorem pool_count (core : Core G F) (bv : F.Adj b v) :
    8 ≤ (pool G F univ b v).card + 1 + codegree G b v ∨
    (N F b).card < 8 := by
  have m : v ∈ N F b \ N G v := mem_sdiff.mpr
    ⟨mem_N.mpr bv,fun h => (mem_N.mp h).ne rfl⟩
  have le : (N F b ∩ N G v).card ≤ codegree G b v :=
    (card_le_card (inter_subset_inter_right (show N F b ⊆ N G b from
      fun _ h => mem_N.mpr (core.1 (mem_N.mp h))))).trans (shared_size G b v).le
  change 8 ≤ ((N F b \ N G v).erase v).card + _ + _ ∨ _
  rw [card_erase_of_mem m]
  have pos := card_pos.mpr ⟨_,m⟩
  have := card_sdiff_add_card_inter (N F b) (N G v)
  omega

theorem Tight.ambient (t : Tight G F) (h : v ∈ marks F b 4) : codegree G b v = 4 :=
  le_antisymm (t.cap ((mem_marks F).mp h).1)
    (((mem_marks F).mp h).2.ge.trans (t.core.host_codegree b v))

theorem Tight.zpool (t : Tight G F) (h : v ∈ marks F b 4) :
    zone F b v = pool G F univ b v := by
  have eq : shared F b v = shared G b v := by
    apply eq_of_subset_of_card_le
    · intro i m
      exact mem_shared.mpr ⟨t.core.1 (mem_shared.mp m).1,t.core.1 (mem_shared.mp m).2⟩
    rw [shared_size,shared_size,t.ambient h,((mem_marks F).mp h).2]
  ext i
  rw [mem_zone,mem_pool]
  exact ⟨fun ⟨ne,u,n⟩ => ⟨ne,u,fun q =>
    n (mem_shared.mp (eq.symm ▸ (mem_shared.mpr ⟨t.core.1 u,q⟩ : i ∈ shared G b v))).2⟩,
    fun ⟨ne,u,n⟩ => ⟨ne,u,fun q => n (t.core.1 q)⟩⟩

theorem Tight.no_three (t : Tight G F) (h : v ∈ marks F b 4)
    {S : Finset V} (sub : S ⊆ zone F b v) (i : Independent G S) : S.card ≤ 2 := by
  by_contra! big
  have e := ((mem_marks F).mp h).1
  have supp : ∀ ⦃u w⦄, F.Adj u w → u ∈ (univ : Finset V) := fun _ _ _ => mem_univ _
  obtain ⟨K,k,kn,ik⟩ := pool_pair t.core t.hk supp e.symm
  rw [t.zpool h] at sub
  obtain ⟨R,_,l,n,z,hz,f⟩ := retain_pairs t.core supp e sub k i ik (by omega)
  rw [card_univ,← common_count,t.ambient h] at n
  have := t.bd b
  have := t.bd v
  exact t.no (.pair b v z R e l hz f (by omega))

theorem Tight.zsize (t : Tight G F) (h : v ∈ marks F b 4) :
    3 ≤ (zone F b v).card ∧ (zone F b v).card ≤ 5 := by
  rw [t.zpool h]
  have e := ((mem_marks F).mp h).1
  have a := (pool_count t.core e).resolve_right (not_lt.mpr (t.core.degree_eight t.hk e))
  have d := t.ambient h
  refine ⟨by omega,?_⟩
  by_contra! large
  have sub : pool G F univ b v ⊆ neighborsIn G univ b := pool_sub t.core (Subset.refl _)
  have tf : TriangleFreeOn G (pool G F univ b v) := fun _ _ _ r s u =>
    (neighborhood_free G t.hk univ b).1 (sub r) (sub s) (sub u)
  obtain ⟨J,j,n,i⟩ := triple_of_six tf large
  rw [← t.zpool h] at j
  have := t.no_three h j i
  omega

theorem Tight.zuniversal (t : Tight G F) (h : v ∈ marks F b 4)
    (m : x ∈ zone F b v) (d : 4 ≤ codegree G b x) (n : y ∈ zone F b v)
    (ne : x ≠ y) : G.Adj x y := by
  by_contra no
  obtain ⟨xv,bx,vx⟩ := mem_pool.mp ((t.zpool h) ▸ m : x ∈ pool G F univ b v)
  obtain ⟨yv,by',vy⟩ := mem_pool.mp ((t.zpool h) ▸ n : y ∈ pool G F univ b v)
  have e := ((mem_marks F).mp h).1
  have sub : ({v,x,y} : Finset V) ⊆ N F b := by
    simp only [insert_subset_iff,singleton_subset_iff,mem_N]
    exact ⟨e,bx,by'⟩
  have ind : Independent G {v,x,y} := by
    intro i j hi hj f
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact f.ne rfl | exact vx f | exact vy f | exact no f | exact vx f.symm | exact vy f.symm | exact no f.symm
  have q := t.score sub ind (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self _ _)) xv.symm
  rw [triple_card xv.symm yv.symm ne,t.ambient h] at q
  omega

theorem Tight.zsmall (t : Tight G F) (h : v ∈ marks F b 4)
    (m : x ∈ zone F b v) (d : 4 ≤ codegree G b x) :
    (zone F b v).card = 3 := by
  have ind : Independent G ((zone F b v).erase x) := by
    intro i j hi hj
    obtain ⟨ix,im⟩ := mem_erase.mp hi
    obtain ⟨jx,jm⟩ := mem_erase.mp hj
    have sub : x ∈ N G b := mem_N.mpr (t.core.1 (mem_zone.mp m).2.1)
    exact (neighborhood_free G t.hk univ b).1 sub
      (mem_N.mpr (t.core.1 (mem_zone.mp im).2.1))
      (mem_N.mpr (t.core.1 (mem_zone.mp jm).2.1))
      (t.zuniversal h m d im ix.symm) (t.zuniversal h m d jm jx.symm)
  have p := t.no_three h (erase_subset _ _) ind
  rw [card_erase_of_mem m] at p
  have := t.zsize h
  omega

theorem Tight.high_neighbors (t : Tight G F) (h : v ∈ marks F b 4)
    (ha : a ∈ shared F b v) (hc : c ∈ shared F b v) (ac : a ≠ c) :
    codegree G b a + codegree G b c ≤ 6 := by
  obtain ⟨e,d⟩ := (mem_marks F).mp h
  have m := t.score (show shared F b v ⊆ N F b from inter_subset_left)
    (t.ind e) ha hc ac
  rw [shared_size,d] at m
  omega

theorem Tight.away (t : Tight G F) (e : F.Adj b a) (d : codegree G b a = 3) (z : V) :
    ∃ K ⊆ pool G F univ a b, Independent G K ∧ K.card = 2 ∧ z ∉ K := by
  let P := pool G F univ a b
  have big : 8 ≤ P.card + 1 + codegree G a b :=
    (pool_count t.core e.symm).resolve_right (not_lt.mpr (t.core.degree_eight t.hk e.symm))
  rw [codeg_comm,d] at big
  have sz : 3 ≤ (P.erase z).card := by
    by_cases m : z ∈ P
    · rw [card_erase_of_mem m]; omega
    · rw [erase_eq_of_notMem m]; omega
  have sub : P.erase z ⊆ neighborsIn G univ a := pool_sub t.core (erase_subset _ _)
  have tf := (neighborhood_free G t.hk univ a).1
  obtain ⟨K,k,n,i⟩ := pair_of_three (G := G) (R := P.erase z)
    (fun _ _ _ u v w => tf (sub u) (sub v) (sub w)) sz
  exact ⟨K,k.trans (erase_subset _ _),i,n,fun q => (mem_erase.mp (k q)).1 rfl⟩

/-- Two middle marks among the four cannot overlap again across the high edge. -/
theorem Tight.no_overlap (t : Tight G F) (h : v ∈ marks F b 4)
    (ha : a ∈ shared F b v) (hc : c ∈ shared F b v) (ac : a ≠ c)
    (ma : codegree F b a = 3) (mc : codegree F b c = 3)
    (vz : F.Adj v z) (az : F.Adj a z) (cz : F.Adj c z) (zb : z ≠ b) : False := by
  have sum := t.high_neighbors h ha hc ac
  have := t.core.host_codegree b a
  have := t.core.host_codegree b c
  have da : codegree G b a = 3 := by omega
  have dc : codegree G b c = 3 := by omega
  obtain ⟨ba,_⟩ := mem_shared.mp ha
  have bc := (mem_shared.mp hc).1
  obtain ⟨K,k,ik,kn,nk⟩ := t.away ba da z
  obtain ⟨L,l,il,ln,nl⟩ := t.away bc dc z
  obtain ⟨e,d⟩ := (mem_marks F).mp h
  have out : z ∉ N G b := by
    intro q
    have eq : shared F b a = shared G b a := by
      apply eq_of_subset_of_card_le
      · exact fun i m => mem_shared.mpr ⟨t.core.1 (mem_shared.mp m).1,
          t.core.1 (mem_shared.mp m).2⟩
      rw [shared_size,shared_size,ma,da]
    have m : z ∈ shared F b a := eq.symm ▸ mem_shared.mpr ⟨mem_N.mp q,t.core.1 az⟩
    exact t.ind e ha (mem_shared.mpr ⟨(mem_shared.mp m).1,vz⟩) (t.core.1 az)
  have m : z ∈ wing G b a K ∩ wing G b c L := mem_inter.mpr
    ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨zb,mem_sdiff.mpr ⟨mem_N.mpr (t.core.1 az),out⟩⟩,nk⟩),
     mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨zb,mem_sdiff.mpr ⟨mem_N.mpr (t.core.1 cz),out⟩⟩,nl⟩)⟩
  have pos := card_pos.mpr ⟨_,m⟩
  have q := t.star (show shared F b v ⊆ N F b from inter_subset_left)
    (t.ind e) ha hc ac k ik kn l il ln
  rw [shared_size,d] at q
  omega

end Erdos151

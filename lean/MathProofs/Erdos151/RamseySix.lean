import MathProofs.Erdos151.RamseyLayers

/-! The upper bound R(3,6) ≤ 18. We use the disjoint rows argument
of Kejriwal, Small Ramsey numbers in Lean, §4 (after Cariolaro).
All sets below are subsets of the original vertex type. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {k : ℕ} {v x y w : V}

theorem ramsey_four [Fintype V] (S : Finset V) : RamseyOn S 9 4 := by
  apply ramsey_of_saturated (k := 3)
  intro F U n h
  have reg : Uniform F U 3 := by
    intro v m
    have a := h.toThin.deg m
    have b := h.toThin.away m
    have c := dual_size (G := F) m
    by_contra bad
    obtain ⟨J,i,s,f⟩ := triple_of_six b.tf (by omega)
    have := b.cap J i f
    omega
  obtain ⟨e,eq⟩ := mass_even F U
  rw [reg.count,n] at eq
  omega

theorem Saturated.two_common [Fintype V] (h : Saturated G S 5) (n : S.card = 18)
    (m : v ∈ S) (a : x ∈ S) (ne : x ≠ v) :
    (label G S v x).card ≤ 2 := by
  by_cases e : G.Adj v x
  · have no : label G S v x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z i
      obtain ⟨b,c,d⟩ := mem_label.mp i
      exact h.tf m a b e c d
    simp [no]
  have i : x ∈ dual G S v := mem_dual.mpr ⟨a,ne,e⟩
  have := h.toThin.second_bound (k := 3) m i ramsey_four
  have av := h.min18 n m
  have ax := h.min18 n a
  omega

theorem Saturated.four_in_row (h : Saturated G S 5) (n : S.card = 18)
    (m : v ∈ S) (u : w ∈ neighborsIn G S v) :
    (neighborsIn G (dual G S v) w).card = 4 := by
  have := h.toThin.row_size m u
  have := h.min18 n (mem_neighbors.mp u).1
  omega

theorem Saturated.disjoint_rows [Fintype V] (h : Saturated G S 5) (n : S.card = 18)
    (m : v ∈ S) :
    ∃ u ∈ neighborsIn G S v, ∃ w ∈ neighborsIn G S v, u ≠ w ∧
      Disjoint (neighborsIn G (dual G S v) u) (neighborsIn G (dual G S v) w) := by
  have reg : Uniform G S 5 := fun _ => h.min18 n
  have a := reg v m
  have b := dual_size (G := G) m
  have c := h.single_lower m
  rw [reg.rows,a] at c
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (singles G S v).card by omega)
  obtain ⟨j,t⟩ := mem_filter.mp i
  obtain ⟨u,p⟩ := card_eq_one.mp t
  have o : u ∈ label G S v x := p.symm ▸ mem_singleton_self u
  obtain ⟨mu,vu,xu⟩ := mem_label.mp o
  have l := mem_neighbors.mpr ⟨mu,vu⟩
  let B := neighborsIn G (dual G S v) u
  have sz : B.card = 4 := h.four_in_row n m l
  have ix : x ∈ B := mem_neighbors.mpr ⟨j,xu.symm⟩
  let K := fun z => (label G S v z).erase u
  have small (z) (r : z ∈ B.erase x) : (K z).card ≤ 1 := by
    obtain ⟨dz,uz⟩ := mem_neighbors.mp (mem_erase.mp r).2
    obtain ⟨mz,ne,_⟩ := mem_dual.mp dz
    have member : u ∈ label G S v z := mem_label.mpr ⟨mu,vu,uz.symm⟩
    have := h.two_common n m mz ne
    unfold K
    rw [card_erase_of_mem member]
    omega
  have le := card_biUnion_le_card_mul (B.erase x) K 1 small
  rw [card_erase_of_mem ix,sz] at le
  have more : ((B.erase x).biUnion K).card < ((neighborsIn G S v).erase u).card := by
    rw [card_erase_of_mem l,a]
    omega
  obtain ⟨w,mw,out⟩ := exists_mem_notMem_of_card_lt_card more
  obtain ⟨wu,uw⟩ := mem_erase.mp mw
  refine ⟨u,l,w,uw,wu.symm,disjoint_left.mpr ?_⟩
  intro z hz gz
  have adj : w ∈ label G S v z :=
    mem_neighbors.mpr ⟨uw,(mem_neighbors.mp gz).2.symm⟩
  have ne : z ≠ x := by
    rintro rfl
    rw [p] at adj
    exact wu (mem_singleton.mp adj)
  exact out (mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨ne,hz⟩,mem_erase.mpr ⟨wu,adj⟩⟩)

theorem Saturated.row_inter [Fintype V] (h : Saturated G S 5) (n : S.card = 18)
    (m : v ∈ S) (u : x ∈ neighborsIn G S v) (j : y ∈ neighborsIn G S v)
    (ne : y ≠ x) :
    (neighborsIn G (dual G S v) x ∩ neighborsIn G (dual G S v) y).card ≤ 1 := by
  obtain ⟨mx,vx⟩ := mem_neighbors.mp u
  obtain ⟨my,vy⟩ := mem_neighbors.mp j
  have sub : neighborsIn G (dual G S v) x ∩ neighborsIn G (dual G S v) y ⊆
      (label G S x y).erase v := by
    intro z r
    obtain ⟨i,k⟩ := mem_inter.mp r
    obtain ⟨dz,xz⟩ := mem_neighbors.mp i
    obtain ⟨mz,nz,_⟩ := mem_dual.mp dz
    exact mem_erase.mpr ⟨nz,mem_label.mpr ⟨mz,xz,(mem_neighbors.mp k).2⟩⟩
  have ok : v ∈ label G S x y := mem_label.mpr ⟨m,vx.symm,vy.symm⟩
  apply (card_le_card sub).trans
  rw [card_erase_of_mem ok]
  have := h.two_common n mx my ne
  omega


/-- Every vertex outside two disjoint rows hits a private vertex of
the first row. Otherwise it can join too many vertices of that row. -/
theorem Saturated.hits_private [Fintype V] (h : Saturated G S 5) (n : S.card = 18)
    (m : v ∈ S) (u : x ∈ neighborsIn G S v) (j : y ∈ neighborsIn G S v)
    (ne : x ≠ y) (dis : Disjoint (neighborsIn G (dual G S v) x)
      (neighborsIn G (dual G S v) y)) (i : w ∈ dual G S v)
    (a : w ∉ neighborsIn G (dual G S v) x) (b : w ∉ neighborsIn G (dual G S v) y) :
    ∃ z ∈ neighborsIn G (singles G S v) x, G.Adj w z := by
  let B := neighborsIn G (dual G S v) x
  let L := label G S v w
  let T := insert x L
  let J := neighborsIn G S v \ insert y T
  let bad := fun z => B ∩ neighborsIn G (dual G S v) z
  let I := B \ J.biUnion bad
  have xl : x ∉ L := fun r => a (mem_neighbors.mpr ⟨i,(mem_label.mp r).2.2.symm⟩)
  have yl : y ∉ L := fun r => b (mem_neighbors.mpr ⟨i,(mem_label.mp r).2.2.symm⟩)
  have yt : y ∉ T := fun r => (mem_insert.mp r).elim ne.symm yl
  have sub : insert y T ⊆ neighborsIn G S v := insert_subset j (insert_subset u
    (show L ⊆ neighborsIn G S v from filter_subset _ _))
  have tsize : T.card = L.card + 1 := card_insert_of_notMem xl
  have jsize : J.card + T.card = 4 := by
    have e := card_le_card sub
    unfold J
    rw [card_sdiff_of_subset sub,card_insert_of_notMem yt,h.min18 n m]
    rw [card_insert_of_notMem yt,h.min18 n m] at e
    omega
  have one (z) (r : z ∈ J) : (bad z).card ≤ 1 := by
    obtain ⟨p,o⟩ := mem_sdiff.mp r
    exact h.row_inter n m u p (by
      rintro rfl
      exact o (mem_insert_of_mem (mem_insert_self _ _)))
  have bound := card_biUnion_le_card_mul J bad 1 one
  have sz : B.card = 4 := h.four_in_row n m u
  have keep : T.card ≤ I.card := by
    have eq := card_sdiff_add_card_inter B (J.biUnion bad)
    have l : (B ∩ J.biUnion bad).card ≤ (J.biUnion bad).card := card_le_card inter_subset_right
    unfold I
    omega
  have part : I ⊆ dual G S v := sdiff_subset.trans (filter_subset _ _)
  have lsub (z) (p : z ∈ I) : label G S v z ⊆ T := by
    intro r q
    obtain ⟨inB,out⟩ := mem_sdiff.mp p
    have rz := mem_neighbors.mpr ⟨part p,(mem_label.mp q).2.2.symm⟩
    by_contra no
    have rj : r ∈ J := mem_sdiff.mpr ⟨(mem_neighbors.mp q).1,by
      intro d
      rcases mem_insert.mp d with rfl|e
      · exact disjoint_left.mp dis inB rz
      · exact no e⟩
    exact out (mem_biUnion.mpr ⟨r,rj,mem_inter.mpr ⟨inB,rz⟩⟩)
  have ind : Independent G I := (neighbors_independent h.tf (mem_neighbors.mp u).1).subset
    (sdiff_subset.trans (filter_subset_filter _ sdiff_subset))
  by_contra no
  have ext : Independent G (insert w I) := by
    apply ind.insert_of
    intro z p wz
    have xz := (mem_neighbors.mp (mem_sdiff.mp p).1).2
    have only : label G S v z = {x} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_neighbors.mpr ⟨u,xz.symm⟩))
      intro r q
      rcases mem_insert.mp (lsub z p q) with rfl|r
      · exact mem_singleton_self _
      exact (disjoint_left.mp (h.toThin.distinct_labels
        (mem_dual.mp (part p)).1 (mem_dual.mp i).1 wz.symm v) q r).elim
    have single : z ∈ singles G S v := mem_filter.mpr ⟨part p,by rw [only,card_singleton]⟩
    exact no ⟨z,mem_neighbors.mpr ⟨single,xz⟩,wz⟩
  have c := h.toThin.substitute (T := T) m (insert_subset i part) ext (by
    intro r p
    rcases mem_insert.mp p with rfl|g
    · exact subset_insert _ _
    · exact lsub r g)
  have out : w ∉ I := fun r => a (mem_sdiff.mp r).1
  rw [card_insert_of_notMem out,h.min18 n m] at c
  omega

theorem ramsey_six [Fintype V] (S : Finset V) : RamseyOn S 18 6 := by
  apply ramsey_of_saturated (k := 5)
  intro F U n h
  obtain ⟨v,m⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨x,u,y,j,ne,dis⟩ := h.disjoint_rows n m
  let R := fun z => neighborsIn F (dual F U v) z
  let D := dual F U v \ (R x ∪ R y)
  have sz : D.card = 4 := by
    have sub : R x ∪ R y ⊆ dual F U v := union_subset (filter_subset _ _) (filter_subset _ _)
    have a := dual_size (G := F) m
    rw [h.min18 n m] at a
    unfold D
    rw [card_sdiff_of_subset sub,card_union_of_disjoint dis,h.four_in_row n m u,
      h.four_in_row n m j]
    omega
  obtain ⟨w,i⟩ := card_pos.mp (show 0 < D.card by omega)
  have hits {a b} (p : a ∈ neighborsIn F U v) (q : b ∈ neighborsIn F U v)
      (d : a ≠ b) (e : Disjoint (R a) (R b)) (same : R a ∪ R b = R x ∪ R y) :
      ∃ z ∈ R a, ∀ t ∈ D, F.Adj z t := by
    have hit (t) (r : t ∈ D) : ∃ z ∈ neighborsIn F (singles F U v) a, F.Adj t z := by
      obtain ⟨g,o⟩ := mem_sdiff.mp r
      rw [← same] at o
      exact h.hits_private n m p q d e g (fun l => o (mem_union_left _ l))
        (fun l => o (mem_union_right _ l))
    obtain ⟨z,bz,_⟩ := hit w i
    have le := h.toThin.private_capacity m p
    rw [h.min18 n m] at le
    have one : (neighborsIn F (singles F U v) a).card ≤ 1 := by omega
    refine ⟨z,mem_neighbors.mpr ⟨(mem_filter.mp (mem_neighbors.mp bz).1).1,
      (mem_neighbors.mp bz).2⟩,?_⟩
    intro t r
    obtain ⟨z',bz',tz⟩ := hit t r
    rw [card_le_one_iff.mp one bz bz']
    exact tz.symm
  obtain ⟨a,p,fa⟩ := hits u j ne dis rfl
  obtain ⟨b,q,fb⟩ := hits j u ne.symm dis.symm (union_comm _ _)
  have ab : b ≠ a := by rintro rfl; exact disjoint_left.mp dis p q
  have small := h.two_common n (mem_dual.mp (mem_neighbors.mp p).1).1
    (mem_dual.mp (mem_neighbors.mp q).1).1 ab
  have all : D ⊆ label F U a b := fun t r =>
    mem_label.mpr ⟨(mem_dual.mp (mem_sdiff.mp r).1).1,fa t r,fb t r⟩
  have := card_le_card all
  omega

end Erdos151

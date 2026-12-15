import MathProofs.Erdos151.Anchors

/-! Uncolorable residuals of orders 48 through 49 and 56 through 57. -/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {R : Finset V} {x y : V}

omit [Fintype V] in
theorem free_two {S : Finset V} {k : ℕ}
    (hx : x ∈ R) (hy : y ∈ R) (ne : x ≠ y) (s : S ⊆ R)
    (legal : Legal G {x,y} S) (free : FreeIn G S k) : FreeIn G R (k + 2) := by
  obtain ⟨T,t,n,f⟩ := free
  obtain ⟨ok,card⟩ := glue G legal t f
  exact ⟨{x,y} ∪ T,union_subset (by simp [insert_subset_iff,singleton_subset_iff,hx,hy]) (t.trans s),by rw [card]; simp [ne]; omega,ok⟩

theorem common_subset (core : Core G F)
    (supp : ∀ ⦃u v⦄, F.Adj u v → u ∈ R) (x y : V) :
    (univ.filter fun z => F.Adj x z ∧ F.Adj y z) ⊆
      neighborsIn G R x ∩ neighborsIn G R y := by
  intro z m
  obtain ⟨a,b⟩ := (mem_filter.mp m).2
  exact mem_inter.mpr ⟨mem_neighbors.mpr ⟨supp a.symm,core.1 a⟩,
    mem_neighbors.mpr ⟨supp b.symm,core.1 b⟩⟩

theorem uncolored_eleven (hk : G.CliqueFree 4)
    (r28 : ∀ U : Finset V, RamseyOn U 28 8)
    (size : 47 ≤ R.card) (badcolor : ¬ ColorableOn G R) : FreeIn G R 11 := by
  by_contra bad
  have cap := degree_cap (k := 10) hk bad
  obtain ⟨Q,core,supp⟩ := core_on badcolor
  obtain ⟨u,v,e,thick⟩ := core.thick
  have big : 3 ≤ (neighborsIn G R u ∩ neighborsIn G R v).card :=
    thick.trans (card_le_card (common_subset core supp u v))
  have a := cap u
  have b := cap v
  obtain ⟨S,s,l,n,z,hz,f⟩ := two_anchors core hk supp e
  have lose := core.lone_bound hk f.symm s supp
  have nine : FreeIn G S 9 := by
    by_contra hn
    have away : u ∉ S := fun us => disjoint_left.mp l.1 (mem_insert_self _ _) us
    have dec : insert u (neighborsIn G S z) ⊆ neighborsIn G R z :=
      insert_subset (mem_neighbors.mpr ⟨supp e,(core.1 f).symm⟩) (filter_subset_filter _ s)
    have deg := card_le_card dec
    rw [card_insert_of_notMem (fun h => away (mem_neighbors.mp h).1)] at deg
    have := cap z
    exact hn (protected_nine hk r28 (by omega) hz (by omega))
  exact bad (free_two (supp e) (supp e.symm) e.ne s l nine)

theorem uncolored_twelve (hk : G.CliqueFree 4)
    (r28 : ∀ U : Finset V, RamseyOn U 28 8) (r41 : ∀ U : Finset V, RamseyOn U 41 10)
    (size : 56 ≤ R.card) (badcolor : ¬ ColorableOn G R) : FreeIn G R 12 := by
  by_contra bad
  have cap := degree_cap (k := 11) hk bad
  obtain ⟨Q,core,supp⟩ := core_on badcolor
  obtain ⟨u,v,e,thick⟩ := core.thick
  have big : 3 ≤ (neighborsIn G R u ∩ neighborsIn G R v).card :=
    thick.trans (card_le_card (common_subset core supp u v))
  have a := cap u
  have b := cap v
  obtain ⟨S,s,l,n,_⟩ := two_anchors core hk supp e
  exact bad (free_two (supp e) (supp e.symm) e.ne s l
    (free_ten hk r28 (r41 S) (by omega)))

theorem active_fortynine (hk : G.CliqueFree 4)
    (r28 : ∀ U : Finset V, RamseyOn U 28 8) (r41 : ∀ U : Finset V, RamseyOn U 41 10)
    (core : Core G F) (bounded : Bounded G) (size : R.card = 49)
    (active : ActiveIn F R) : FreeIn G R 11 := by
  by_cases c : ColorableOn G R
  · obtain ⟨u,hu,v,e⟩ := active
    by_contra bad
    have hi := bounded u
    have d := degree_cap (k := 10) hk bad u
    have l := core.lone_bound hk e (subset_univ R) (fun _ _ _ => mem_univ _)
    obtain ⟨S,s,n,h⟩ := protected_residual (d := 8) size (r41 R) c hu (by omega)
    exact bad ⟨S,s,n.ge,h⟩
  · exact uncolored_eleven hk r28 (by omega) c

end Erdos151

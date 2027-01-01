import MathProofs.Erdos151.Core

/-! Residual transfers in the ambient graph, including uncolorable residuals. -/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {R S U : Finset V}
  {k m : ℕ} {x y : V}

omit [Fintype V] in
theorem FreeIn.mono (h : FreeIn G S k) (sub : S ⊆ R) : FreeIn G R k := by
  obtain ⟨T,s,n,f⟩ := h
  exact ⟨T,s.trans sub,n,f⟩

omit [Fintype V] in
theorem degree_cap (hk : G.CliqueFree 4) (bad : ¬ FreeIn G R (k + 1)) (x : V) :
    (neighborsIn G R x).card ≤ k := by
  by_contra! high
  exact bad ⟨_,filter_subset _ _,high,neighborhood_free G hk R x⟩

omit [Fintype V] in
theorem pair_of_three (t : TriangleFreeOn G R) (size : 3 ≤ R.card) :
    ∃ S ⊆ R, S.card = 2 ∧ Independent G S := by
  obtain ⟨T,hT,n⟩ := exists_subset_card_eq size
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp n
  have ha := hT (mem_insert_self _ _)
  have hb : b ∈ R := hT (by simp)
  have hc : c ∈ R := hT (by simp)
  have pair {u v : V} (hu : u ∈ R) (hv : v ∈ R) (ne : u ≠ v) (no : ¬ G.Adj u v) :
      ∃ S ⊆ R, S.card = 2 ∧ Independent G S := by
    refine ⟨{u,v},by simp [insert_subset_iff,singleton_subset_iff,hu,hv],by simp [ne],?_⟩
    intro i j hi hj e
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact e.ne rfl
    · exact no e
    · exact no e.symm
    · exact e.ne rfl
  by_cases u : G.Adj a b
  · by_cases v : G.Adj a c
    · exact pair hb hc bc (t ha hb hc u v)
    · exact pair ha hc ac v
  · exact pair ha hb ab u

omit [Fintype V] in
theorem triple_of_six (t : TriangleFreeOn G R) (size : 6 ≤ R.card) :
    ∃ S ⊆ R, S.card = 3 ∧ Independent G S := by
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide) size)
  let N := neighborsIn G R v
  have sub : N ⊆ R := filter_subset _ _
  by_cases d : 3 ≤ N.card
  · obtain ⟨T,s,n⟩ := exists_subset_card_eq d
    exact ⟨T,s.trans sub,n,(neighbors_independent t hv).subset s⟩
  let U := R \ insert v N
  have enough : 3 ≤ U.card := by
    have sz := card_insert_le v N
    dsimp [U]
    rw [card_sdiff_of_subset (insert_subset hv sub)]
    omega
  have ur : U ⊆ R := sdiff_subset
  have tf : TriangleFreeOn G U := fun _ _ _ a b c => t (ur a) (ur b) (ur c)
  obtain ⟨S,s,n,i⟩ := pair_of_three tf enough
  have out (x) (hx : x ∈ S) := (mem_sdiff.mp (s hx)).2
  have nv : v ∉ S := fun h => out v h (mem_insert_self _ _)
  exact ⟨insert v S,insert_subset hv (s.trans ur),by rw [card_insert_of_notMem nv,n],
    i.insert_of fun x hx e => out x hx
      (mem_insert_of_mem (mem_neighbors.mpr ⟨ur (s hx),e⟩))⟩

omit [Fintype V] in
/-- Trim the residual to the requested size, preserving any chosen subset J. -/
theorem safe_residual (hx : x ∈ R) {J : Finset V}
    (sub : J ⊆ neighborsIn G R x) (ind : Independent G J) (safe : ∀ z ∈ J, ¬ Lone G x z)
    (small : J.card ≤ m)
    (budget : m + (neighborsIn G R x).card + 1 ≤ R.card + J.card) :
    ∃ S ⊆ R, J ⊆ S ∧ S.card = m ∧ Legal G {x} S := by
  let D := neighborsIn G R x
  let U := (R \ insert x D) ∪ J
  have jr : J ⊆ R := sub.trans (filter_subset _ _)
  have n : x ∉ D := fun h => (mem_neighbors.mp h).2.ne rfl
  have dj : J ⊆ D := sub
  have dis : Disjoint (R \ insert x D) J :=
    disjoint_left.mpr fun _ h a => (mem_sdiff.mp h).2 (mem_insert_of_mem (dj a))
  have size : m ≤ U.card := by
    dsimp [U]
    rw [card_union_of_disjoint dis,card_sdiff_of_subset
      (insert_subset hx (show D ⊆ R from filter_subset _ _)),card_insert_of_notMem n]
    change m + D.card + 1 ≤ _ at budget
    omega
  obtain ⟨S,js,su,sz⟩ := exists_subsuperset_card_eq (show J ⊆ U from subset_union_right)
    small size
  have sr : S ⊆ R := su.trans (union_subset sdiff_subset jr)
  have nx : x ∉ S := by
    intro h
    rcases mem_union.mp (su h) with p | p
    · exact (mem_sdiff.mp p).2 (mem_insert_self _ _)
    · exact n (dj p)
  have keep {y : V} (hy : y ∈ {x} ∪ S) (e : G.Adj x y) : y ∈ J := by
    rcases mem_union.mp hy with h | h
    · exact False.elim (e.ne (mem_singleton.mp h).symm)
    rcases mem_union.mp (su h) with p | p
    · exact False.elim ((mem_sdiff.mp p).2 (mem_insert_of_mem
        (mem_neighbors.mpr ⟨sr h,e⟩)))
    · exact p
  refine ⟨S,sr,js,sz,disjoint_singleton_left.mpr nx,?_⟩
  intro b hb
  obtain rfl := mem_singleton.mp hb
  exact ⟨fun y hy lone => safe _ (keep hy lone.1) lone,
    ind.subset fun _ h => keep (mem_neighbors.mp h).1 (mem_neighbors.mp h).2⟩

theorem anchor_residual (core : Core G F) (hx : x ∈ R) {J : Finset V}
    (sub : J ⊆ neighborsIn F R x) (ind : Independent G J)
    (small : J.card ≤ m)
    (budget : m + (neighborsIn G R x).card + 1 ≤ R.card + J.card) :
    ∃ S ⊆ R, J ⊆ S ∧ S.card = m ∧ Legal G {x} S :=
  safe_residual hx (fun _ h => mem_neighbors.mpr
    ⟨(mem_neighbors.mp (sub h)).1,core.1 (mem_neighbors.mp (sub h)).2⟩)
    ind (fun _ h => core.not_lone (mem_neighbors.mp (sub h)).2) small budget

omit [Fintype V] in
theorem free_anchor (hx : x ∈ R) (sub : S ⊆ R) (legal : Legal G {x} S)
    (free : FreeIn G S k) : FreeIn G R (k+1) := by
  obtain ⟨T,hT,n,f⟩ := free
  obtain ⟨ok,card⟩ := glue G legal hT f
  refine ⟨{x} ∪ T,union_subset (singleton_subset_iff.mpr hx) (hT.trans sub),?_,ok⟩
  rw [card,card_singleton]
  omega

/-- A local Ramsey guarantee extends to any other subset by isolating
vertices outside the m-set on which the guarantee will be used. -/
theorem ramsey_restrict {r : ℕ} (enough : r ≤ Fintype.card V) (small : m ≤ r)
    (ram : ∀ S : Finset V, S.card = r → RamseyOn S m k) : RamseyOn R m k := by
  intro C tf U sub sz
  obtain ⟨W,uw,_,w⟩ := exists_subsuperset_card_eq (subset_univ U)
    (by omega : U.card ≤ r) (by simpa using enough)
  have t : TriangleFreeOn (inside C U) W := by
    intro a b c _ _ _ ab ac bc
    exact tf (sub ab.2.1) (sub ab.2.2) (sub ac.2.2) ab.1 ac.1 bc.1
  obtain ⟨I,s,n,i⟩ := ram W w _ t U uw sz
  exact ⟨I,s,n,fun _ _ hx hy e => i hx hy ⟨e,s hx,s hy⟩⟩

omit [Fintype V] in
theorem colored_free (ram : RamseyOn R m k) (size : m ≤ R.card)
    (color : ColorableOn G R) : FreeIn G R k := by
  obtain ⟨A,B,h⟩ := color
  obtain ⟨U,u,n⟩ := exists_subset_card_eq size
  obtain ⟨I,s,sz,i⟩ := ram _ (augmented_triangleFree h.red h.redFree) U u n
  exact ⟨I,s.trans u,sz.ge,free_of_independent h (s.trans u) i⟩

theorem free_eight (hk : G.CliqueFree 4) (ram : RamseyOn R m 8)
    (size : m ≤ R.card) : FreeIn G R 8 := by
  by_cases c : ColorableOn G R
  · exact colored_free ram size c
  obtain ⟨Q,core,supp⟩ := core_on c
  obtain ⟨x,y,e⟩ := core.edge
  have sub : neighborsIn Q univ x ⊆ neighborsIn G R x :=
    fun _ h => mem_neighbors.mpr
      ⟨supp (mem_neighbors.mp h).2.symm,core.1 (mem_neighbors.mp h).2⟩
  exact ⟨_,filter_subset _ _,(core.degree_eight hk e).trans (card_le_card sub),
    neighborhood_free G hk R x⟩

theorem Core.triple (core : Core G F) (hk : G.CliqueFree 4)
    (supp : ∀ ⦃u v⦄, F.Adj u v → u ∈ R) (e : F.Adj x y) :
    ∃ J ⊆ neighborsIn F R x, J.card = 3 ∧ Independent G J := by
  have sub : neighborsIn F R x ⊆ neighborsIn G R x :=
    fun _ h => mem_neighbors.mpr ⟨(mem_neighbors.mp h).1,core.1 (mem_neighbors.mp h).2⟩
  have t : TriangleFreeOn G (neighborsIn F R x) :=
    fun _ _ _ a b c => (neighborhood_free G hk R x).1 (sub a) (sub b) (sub c)
  have all : neighborsIn F univ x ⊆ neighborsIn F R x := fun _ h =>
    mem_neighbors.mpr ⟨supp (mem_neighbors.mp h).2.symm,(mem_neighbors.mp h).2⟩
  exact triple_of_six t ((show 6 ≤ 8 by decide).trans
    ((core.degree_eight hk e).trans (card_le_card all)))

theorem uncolored_nine_from {m : ℕ} (hk : G.CliqueFree 4) (enough : 3 ≤ m)
    (ram : ∀ U : Finset V, RamseyOn U m 8)
    (size : m + 6 ≤ R.card) (badcolor : ¬ ColorableOn G R) : FreeIn G R 9 := by
  by_contra bad
  obtain ⟨Q,core,supp⟩ := core_on badcolor
  obtain ⟨u,v,e⟩ := core.edge
  obtain ⟨J,j,n,i⟩ := core.triple hk supp e
  have cap := degree_cap (k := 8) hk bad u
  obtain ⟨S,s,_,sz,legal⟩ := anchor_residual (m := m) core (supp e) j i
    (by omega) (by omega)
  exact bad (free_anchor (supp e) s legal (free_eight hk (ram S) sz.ge))

theorem uncolored_nine (hk : G.CliqueFree 4)
    (ram : ∀ U : Finset V, RamseyOn U 28 8)
    (size : 34 ≤ R.card) (badcolor : ¬ ColorableOn G R) : FreeIn G R 9 :=
  uncolored_nine_from hk (by decide : 3 ≤ 28) ram size badcolor

/-- A protected witness on 34, 35 (or more) vertices. The ambient cap is
taken before adding original lone edges to both colors. -/
theorem protected_nine (hk : G.CliqueFree 4)
    (ram : ∀ U : Finset V, RamseyOn U 28 8) (size : 34 ≤ R.card) (mem : x ∈ R)
    (cap : (neighborsIn G R x).card + (R.filter (Lone G x)).card < 2 * (R.card - 28)) :
    FreeIn G R 9 := by
  by_cases c : ColorableOn G R
  · obtain ⟨S,s,n,f⟩ := protected_residual (d := R.card - 28) (by omega)
      (ram R) c mem (by omega)
    exact ⟨S,s,n.ge,f⟩
  · exact uncolored_nine hk ram size c

theorem active_thirtyfive (hk : G.CliqueFree 4)
    (ram : ∀ U : Finset V, RamseyOn U 28 8)
    (core : Core G F) (size : 35 ≤ R.card) (active : ActiveIn F R)
    (cap : ∀ u ∈ R, (neighborsIn G univ u).card ≤ 12) : FreeIn G R 9 := by
  obtain ⟨u,hu,v,e⟩ := active
  by_contra bad
  have d := degree_cap (k := 8) hk bad u
  have l := core.lone_bound hk e (subset_univ R) (fun _ _ _ => mem_univ _)
  have hi := cap u hu
  exact bad (protected_nine hk ram (by omega) hu (by omega))

theorem free_ten (hk : G.CliqueFree 4)
    (r28 : ∀ U : Finset V, RamseyOn U 28 8) (r41 : RamseyOn R 41 10)
    (size : 41 ≤ R.card) : FreeIn G R 10 := by
  by_cases c : ColorableOn G R
  · exact colored_free r41 size c
  by_contra bad
  obtain ⟨Q,core,supp⟩ := core_on c
  obtain ⟨u,v,e⟩ := core.edge
  obtain ⟨J,j,n,i⟩ := core.triple hk supp e
  have cap := degree_cap (k := 9) hk bad
  obtain ⟨S,s,js,sz,legal⟩ := anchor_residual (m := 34) core (supp e) j i
    (by omega) (by have := cap u; omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < J.card by omega)
  have edge := (mem_neighbors.mp (j hw)).2.symm
  have lone := core.lone_bound hk edge s supp
  have d : neighborsIn G S w ⊆ neighborsIn G R w := filter_subset_filter _ s
  have h := card_le_card d
  have := cap w
  exact bad (free_anchor (supp e) s legal (protected_nine hk r28 sz.ge (js hw) (by omega)))

end Erdos151

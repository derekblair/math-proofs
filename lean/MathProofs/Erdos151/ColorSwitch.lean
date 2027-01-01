import MathProofs.Erdos151.Ramsey43

/-! Changing the colors at one vertex while fixing all other edges.
The only tight case needs a split of a five-vertex link. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G F A B : SimpleGraph V} {S R T : Finset V} {v w x y : V}

variable [Fintype V]

/-- A five-vertex triangle-free graph with an edge outside B splits
into two independent parts for the two colors, with at most two in the
first part. In a saturated envelope of maximum degree two, use the
vertex opposite the specified edge of the five-cycle. -/
theorem split_five (tf : TriangleFreeOn G S) (size : S.card = 5)
    (sub : B ≤ G) (mx : x ∈ S) (my : y ∈ S) (xy : G.Adj x y) (miss : ¬ B.Adj x y) :
    ∃ K ⊆ S, K.card ≤ 2 ∧ Independent G K ∧ Independent B (S \ K) := by
  have h : Thin G S 5 := ⟨tf,fun _ s _ => (card_le_card s).trans size.le⟩
  obtain ⟨H,le,sat⟩ := h.saturate_ext
  by_cases high : ∃ z ∈ S, 3 ≤ (neighborsIn H S z).card
  · obtain ⟨z,m,d⟩ := high
    let N := neighborsIn H S z
    have s : N ⊆ S := filter_subset _ _
    have low : (S \ N).card ≤ 2 := by
      rw [card_sdiff_of_subset s]
      change 3 ≤ N.card at d
      omega
    have i : Independent H (S \ N) := by
      intro a b ha hb e
      have az : a ≠ z := by
        rintro rfl
        exact (mem_sdiff.mp hb).2 (mem_neighbors.mpr ⟨(mem_sdiff.mp hb).1,e⟩)
      have bz : b ≠ z := by
        rintro rfl
        exact (mem_sdiff.mp ha).2 (mem_neighbors.mpr ⟨(mem_sdiff.mp ha).1,e.symm⟩)
      have out : z ∈ S \ N :=
        mem_sdiff.mpr ⟨m,fun t => (mem_neighbors.mp t).2.ne rfl⟩
      have := triple_in ha hb out e.ne az bz
      omega
    refine ⟨_,sdiff_subset,low,i.subgraph le,?_⟩
    apply ((neighbors_independent sat.tf m).subgraph (sub.trans le)).subset
    intro a ha
    by_contra out
    exact (mem_sdiff.mp ha).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,out⟩)
  push Not at high
  have reg (z) (m : z ∈ S) : (neighborsIn H S z).card = 2 := by
    have sum := sum_le_sum (s := neighborsIn H S z)
      (fun _ u => Nat.le_of_lt_succ (high _ (mem_neighbors.mp u).1))
    rw [sum_const,smul_eq_mul] at sum
    have t := sum_le_sum (s := dual H S z) (fun _ u => Nat.succ_le_of_lt (card_pos.mpr (sat.label_nonempty m u)))
    rw [sum_const,smul_eq_mul,Nat.mul_succ,Nat.mul_zero,zero_add] at t
    have eq := sat.toThin.cross m
    have := dual_size (G := H) m
    have := high z m
    unfold rowsum at eq
    omega
  have outside : ¬ S ⊆ neighborsIn H S x ∪ neighborsIn H S y := by
    intro incl
    have c := (card_le_card incl).trans (card_union_le _ _)
    rw [reg _ mx,reg _ my,size] at c
    omega
  obtain ⟨z,m,out⟩ := not_subset.mp outside
  have adj := le xy
  have zx : z ≠ x := by
    rintro rfl
    exact out (mem_union.mpr (.inr (mem_neighbors.mpr ⟨m,adj.symm⟩)))
  have zy : z ≠ y := by
    rintro rfl
    exact out (mem_union.mpr (.inl (mem_neighbors.mpr ⟨m,adj⟩)))
  have hx : x ∈ S \ neighborsIn H S z := mem_sdiff.mpr ⟨mx,fun a =>
    out (mem_union.mpr (.inl (mem_neighbors.mpr ⟨m,(mem_neighbors.mp a).2.symm⟩)))⟩
  have hy : y ∈ S \ neighborsIn H S z := mem_sdiff.mpr ⟨my,fun a =>
    out (mem_union.mpr (.inr (mem_neighbors.mpr ⟨m,(mem_neighbors.mp a).2.symm⟩)))⟩
  have hz : z ∈ S \ neighborsIn H S z :=
    mem_sdiff.mpr ⟨m,fun a => (mem_neighbors.mp a).2.ne rfl⟩
  have eq : ({z,x,y} : Finset V) = S \ neighborsIn H S z := by
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hz,insert_subset_iff.mpr
      ⟨hx,singleton_subset_iff.mpr hy⟩⟩)
    have subz : neighborsIn H S z ⊆ S := filter_subset _ _
    rw [triple_card zx zy xy.ne,card_sdiff_of_subset subz,reg z m,size]
  refine ⟨neighborsIn H S z,filter_subset _ _,(reg z m).le,(neighbors_independent sat.tf m).subgraph le,?_⟩
  rw [← eq]
  have ax : ¬ B.Adj z x := fun e => (mem_sdiff.mp hx).2
    (mem_neighbors.mpr ⟨mx,le (sub e)⟩)
  have ay : ¬ B.Adj z y := fun e => (mem_sdiff.mp hy).2
    (mem_neighbors.mpr ⟨my,le (sub e)⟩)
  intro i j a b e
  simp only [mem_insert,mem_singleton] at a b
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    first | exact e.ne rfl | exact ax e | exact ay e | exact miss e |
      exact ax e.symm | exact ay e.symm | exact miss e.symm

def liveLink (G : SimpleGraph V) (R : Finset V) (w : V) :=
  neighborsIn G R w \ R.filter (Lone G w)

omit [Fintype V] in
theorem live_size (G : SimpleGraph V) (R : Finset V) (w : V) :
    (liveLink G R w).card + (R.filter (Lone G w)).card = (neighborsIn G R w).card := by
  have s : R.filter (Lone G w) ⊆ neighborsIn G R w :=
    fun _ m => mem_neighbors.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.1⟩
  exact card_sdiff_add_card_eq_card s

omit [Fintype V] in
/-- Edges incident to w that are lone in the host do not belong to a triangle.
They can all be sent to the second color before augmentation. -/
theorem live_independent {K : Finset V} (sub : B ≤ G)
    (ind : Independent B (liveLink G R w \ K)) :
    Independent B (neighborsIn G R w \ K) := by
  intro x y a b e
  have add {i j} (m : i ∈ neighborsIn G R w \ K)
      (n : j ∈ neighborsIn G R w \ K) (adj : B.Adj i j) : i ∈ liveLink G R w \ K := by
    obtain ⟨u,t⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨u,fun l => (mem_filter.mp l).2.2
      ⟨j,(mem_neighbors.mp (mem_sdiff.mp n).1).2,sub adj⟩⟩,t⟩
  exact ind (add a b e) (add b a e.symm) e

theorem paint_at {K : Finset V} (sub : A ≤ G) (tf : TriangleFreeOn A R)
    (i : Independent A K) (w : V) :
    TriangleFreeOn (spokes G (inside A (R.erase w)) w K) R := by
  have s : inside A (R.erase w) ≤ inside G (univ.erase w) := by
    rintro a b ⟨e,m,n⟩
    exact ⟨sub e,mem_erase.mpr ⟨(mem_erase.mp m).1,mem_univ _⟩,
      mem_erase.mpr ⟨(mem_erase.mp n).1,mem_univ _⟩⟩
  have free : TriangleFreeOn (inside A (R.erase w)) univ := by
    intro a b c _ _ _ ab ac bc
    exact tf (mem_erase.mp ab.2.1).2 (mem_erase.mp ab.2.2).2 (mem_erase.mp ac.2.2).2
      ab.1 ac.1 bc.1
  exact fun _ _ _ _ _ _ => spokes_free s free (i.subgraph inside_le)
    (mem_univ _) (mem_univ _) (mem_univ _)

/-- Change only w's spokes. The other protected vertex z is not
adjacent to w, so its first augmented degree does not increase. -/
theorem GoodOn.repaint (c : GoodOn G R A B) {K : Finset V}
    (ik : Independent A K) (rest : Independent B (liveLink G R w \ K))
    (ne : v ≠ w) (zw : ¬ G.Adj v w) :
    ∃ C D, GoodOn G R C D ∧
      (neighborsIn (augment G C) R w).card ≤ K.card + (R.filter (Lone G w)).card ∧
      (neighborsIn (augment G C) R v).card ≤ (neighborsIn (augment G A) R v).card := by
  let P := neighborsIn G R w \ K
  let C := spokes G (inside A (R.erase w)) w K
  let D := spokes G (inside B (R.erase w)) w P
  have ca : C ≤ G := spokes_le (inside_le.trans c.red)
  have db : D ≤ G := spokes_le (inside_le.trans c.blue)
  have paint {u : V} (m : u ∈ R) (e : G.Adj w u) : C.Adj w u ∨ D.Adj w u := by
    by_cases t : u ∈ K
    · exact .inl (.inr ⟨e,.inl ⟨rfl,t⟩⟩)
    · exact .inr (.inr ⟨e,.inl ⟨rfl,mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨m,e⟩,t⟩⟩⟩)
  have mark {X : SimpleGraph V} {I : Finset V} {u : V}
      (e : (spokes G (inside X (R.erase w)) w I).Adj w u) : u ∈ I := by
    rcases e with a|⟨f,p⟩
    · exact (notMem_erase _ _ a.2.1).elim
    · exact p.elim And.right (fun t => (f.ne t.1.symm).elim)
  have unique {u : V} (p : C.Adj w u) (q : D.Adj w u) : False :=
    (mem_sdiff.mp (mark q)).2 (mark p)
  refine ⟨C,D,⟨ca,db,paint_at c.red c.redFree ik w,
    paint_at c.blue c.blueFree (live_independent c.blue rest) w,?_,?_⟩,?_,?_⟩
  · intro x y i j e
    by_cases a : x = w
    · subst x; exact paint j e
    by_cases b : y = w
    · subst y; exact (paint i e.symm).imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm
    exact (c.cover i j e).imp (fun t => .inl ⟨t,mem_erase.mpr ⟨a,i⟩,mem_erase.mpr ⟨b,j⟩⟩)
      (fun t => .inl ⟨t,mem_erase.mpr ⟨a,i⟩,mem_erase.mpr ⟨b,j⟩⟩)
  · intro x y i j p q
    by_cases a : x = w
    · subst x; exact unique p q
    by_cases b : y = w
    · subst y; exact unique p.symm q.symm
    exact c.disjoint i j (spokes_away a b p).1 (spokes_away a b q).1
  · apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro u m
    obtain ⟨i,e⟩ := mem_neighbors.mp m
    exact mem_union.mpr (e.imp mark (fun l => mem_filter.mpr ⟨i,l⟩))
  · apply card_le_card
    intro u m
    obtain ⟨i,e⟩ := mem_neighbors.mp m
    refine mem_neighbors.mpr ⟨i,e.imp_left ?_⟩
    intro p
    have out : u ≠ w := by
      rintro rfl
      exact zw (ca p)
    exact (spokes_away ne out p).1

end Erdos151

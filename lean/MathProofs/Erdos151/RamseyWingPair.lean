import MathProofs.Erdos151.RamseyActiveBasic

/-! Two exterior vertices for a star. A leaf with no exclusive
candidate has two independent core neighbors that are safe at *both*
leaves. The opposite spoke need only be live in the host. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G F : SimpleGraph V} {a b c : V} {P W : Finset V}

def SafeAt (G : SimpleGraph V) (a : V) (W : Finset V) : Prop :=
  (∀ w ∈ W, ¬ Lone G a w) ∧ Independent G (neighborsIn G W a)

theorem safe_singleton (e : ¬ Lone G a b) (no : ¬ G.Adj a c) :
    SafeAt G a {b,c} := by
  have one : neighborsIn G {b,c} a ⊆ {b} := by
    intro w i
    obtain ⟨m,f⟩ := mem_neighbors.mp i
    exact mem_singleton.mpr ((mem_insert.mp m).resolve_right (fun j => no (mem_singleton.mp j ▸ f)))
  refine ⟨?_,(one_independent G b).subset one⟩
  intro w i f
  have eq := mem_singleton.mp (one (mem_neighbors.mpr ⟨i,f.1⟩))
  exact e (eq ▸ f)

variable [Fintype V]

/-- In the link at a, the pool opposite b must carry an edge of
each color in every coloring after deleting a. -/
theorem pool_edge {X Y : SimpleGraph V} (core : Core G F) (hk : G.CliqueFree 4)
    (ba : F.Adj b a) (h : GoodOn (inside F (univ.erase a)) univ X Y) :
    ∃ v ∈ pool G F univ a b, ∃ w ∈ pool G F univ a b, X.Adj v w := by
  let D := pool G F univ a b
  by_contra none
  have ind : Independent X D := fun u v i j e => none ⟨u,i,v,j,e⟩
  have rest {v} (i : v ∈ N F a \ insert b D) : v ∈ N G a ∧ G.Adj b v := by
    obtain ⟨m,n⟩ := mem_sdiff.mp i
    have av := mem_N.mp m
    refine ⟨mem_N.mpr (core.1 av),?_⟩
    by_contra no
    exact n (mem_insert_of_mem (mem_pool.mpr ⟨fun e => n (mem_insert.mpr (.inl e)),av,no⟩))
  apply core.no_split h (ind.insert_of (b := b) fun v i e =>
    (mem_pool.mp i).2.2 (core.1 (h.red e).1))
  intro v w i j e
  exact (neighborhood_free G hk univ a).1 (mem_N.mpr (core.1 ba.symm))
    (rest i).1 (rest j).1 (rest i).2 (rest j).2 (core.1 (h.blue e).1)

set_option maxHeartbeats 800000 in
theorem shared_pair (core : Core G F) (hk : G.CliqueFree 4) (ba : F.Adj b a)
    (all : ∀ v ∈ pool G F univ a b, G.Adj c v) :
    ∃ W ⊆ pool G F univ a b, W.card = 2 ∧ SafeAt G a W ∧ SafeAt G c W := by
  let D := pool G F univ a b
  let S := D.filter fun v => ∃ w ∈ D, G.Adj v w
  obtain ⟨X,Y,h⟩ := core.smaller (inside_le (R := univ.erase a)) ba.symm
    (fun g => notMem_erase _ _ g.2.1)
  obtain ⟨u,i,v,j,r⟩ := pool_edge core hk ba h
  obtain ⟨x,k,y,l,t⟩ := pool_edge core hk ba h.flip
  have uv := core.1 (h.red r).1
  have xy := core.1 (h.blue t).1
  have m : u ∈ S := mem_filter.mpr ⟨i,v,j,uv⟩
  have n : v ∈ S := mem_filter.mpr ⟨j,u,i,uv.symm⟩
  have p : x ∈ S := mem_filter.mpr ⟨k,y,l,xy⟩
  have q : y ∈ S := mem_filter.mpr ⟨l,x,k,xy.symm⟩
  have big : 3 ≤ S.card := by
    by_contra! small
    have eq : ({u,v} : Finset V) = S := eq_of_subset_of_card_le
      (insert_subset m (singleton_subset_iff.mpr n)) (by rw [card_pair_eq_two_iff.mpr r.ne]; omega)
    rw [← eq] at p q
    simp only [mem_insert,mem_singleton] at p q
    have dis := h.disjoint (mem_univ _) (mem_univ _) r
    rcases p with rfl|rfl <;> rcases q with rfl|rfl <;>
      first | exact t.ne rfl | exact dis t | exact dis t.symm
  have s : S ⊆ D := filter_subset _ _
  have sub : S ⊆ neighborsIn G univ a := pool_sub core s
  have tf : TriangleFreeOn G S := fun _ _ _ i j k =>
    (neighborhood_free G hk univ a).1 (sub i) (sub j) (sub k)
  obtain ⟨W,w,size,ind⟩ := pair_of_three tf big
  refine ⟨W,w.trans s,size,⟨fun _ i => core.not_lone (mem_pool.mp (s (w i))).2.1,
    ind.subset (filter_subset _ _)⟩,?_,ind.subset (filter_subset _ _)⟩
  intro z i f
  obtain ⟨d,m,g⟩ := (mem_filter.mp (w i)).2
  exact f.2 ⟨d,all d m,g⟩

def Exterior (G F : SimpleGraph V) (b : V) (W : Finset V) : Prop :=
  ∀ w ∈ W, w ≠ b ∧ ¬ G.Adj b w ∧ ∃ v, F.Adj w v

theorem pool_exterior (p : W ⊆ pool G F univ a b) : Exterior G F b W := by
  intro w i
  obtain ⟨ne,e,no⟩ := mem_pool.mp (p i)
  exact ⟨ne,no,a,e.symm⟩

theorem cross_wings {x y : V} (core : Core G F)
    (i : x ∈ pool G F univ a b) (cx : ¬ G.Adj c x)
    (j : y ∈ pool G F univ c b) (ay : ¬ G.Adj a y) :
    ({x,y} : Finset V).card = 2 ∧ Exterior G F b {x,y} ∧ SafeAt G a {x,y} ∧ SafeAt G c {x,y} := by
  obtain ⟨xb,ax,bx⟩ := mem_pool.mp i
  obtain ⟨yb,cy,by'⟩ := mem_pool.mp j
  have ne : x ≠ y := by rintro rfl; exact cx (core.1 cy)
  refine ⟨card_pair_eq_two_iff.mpr ne,?_,safe_singleton (core.not_lone ax) ay,?_⟩
  · intro w m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact ⟨xb,bx,a,ax.symm⟩
    exact ⟨yb,by',c,cy.symm⟩
  rw [pair_comm]
  exact safe_singleton (core.not_lone cy) cx

theorem wing_pair (core : Core G F) (hk : G.CliqueFree 4)
    (ba : F.Adj b a) (bc : F.Adj b c) :
    ∃ W : Finset V, W.card = 2 ∧ Exterior G F b W ∧ SafeAt G a W ∧ SafeAt G c W := by
  by_cases l : ∀ v ∈ pool G F univ a b, G.Adj c v
  · obtain ⟨W,p,t,f,g⟩ := shared_pair core hk ba l
    exact ⟨W,t,pool_exterior p,f,g⟩
  by_cases r : ∀ v ∈ pool G F univ c b, G.Adj a v
  · obtain ⟨W,p,t,f,g⟩ := shared_pair core hk bc r
    exact ⟨W,t,pool_exterior p,g,f⟩
  push Not at l r
  obtain ⟨x,i,f⟩ := l
  obtain ⟨y,j,g⟩ := r
  exact ⟨{x,y},cross_wings core i f j g⟩

end Erdos151.ActiveCuts

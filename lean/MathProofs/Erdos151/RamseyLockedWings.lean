import MathProofs.Erdos151.RamseyStarExchange
import MathProofs.Erdos151.RamseyRetainedPair

/-! Rigidity of a failed exchange. If every safe pair makes a triangle
with z, there is only one exclusive candidate on each side and at
most one candidate common to the two core pools. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G F : SimpleGraph V} {a b c x y z : V} {W : Finset V}

def Locked (G F : SimpleGraph V) (b a c z : V) : Prop :=
  ∀ W : Finset V, W.card = 2 → Exterior G F b W → SafeAt G a W → SafeAt G c W →
    G.IsClique (↑(insert z W) : Set V)

theorem Locked.flip (lock : Locked G F b a c z) : Locked G F b c a z :=
  fun W n e p q => lock W n e q p

variable [Fintype V]

theorem safe_pool (core : Core G F) (s : W ⊆ pool G F univ a b) (ind : Independent G W) :
    SafeAt G a W :=
  ⟨fun _ i => core.not_lone (mem_pool.mp (s i)).2.1,ind.subset (filter_subset _ _)⟩

theorem Locked.exclusive (lock : Locked G F b a c z) (core : Core G F)
    (hk : G.CliqueFree 4) (ba : F.Adj b a) :
    ∃ x ∈ pool G F univ a b, ¬ G.Adj c x := by
  by_contra! all
  obtain ⟨W,s,n,p,q⟩ := shared_pair core hk ba all
  have clique := lock W n (pool_exterior s) p q
  obtain ⟨v,i,w,j,ne⟩ := one_lt_card.mp (show 1 < W.card by omega)
  have sub : W ⊆ neighborsIn G W a := fun _ h =>
    mem_neighbors.mpr ⟨h,core.1 (mem_pool.mp (s h)).2.1⟩
  exact p.2 (sub i) (sub j) (clique (mem_insert_of_mem i) (mem_insert_of_mem j) ne)

/-- An exclusive vertex sees every other candidate on its own side
whose contact with the opposite leaf is absent or live. -/
theorem Locked.hits (lock : Locked G F b a c z) (core : Core G F)
    (i : x ∈ pool G F univ a b) (cx : ¬ G.Adj c x) (j : y ∈ pool G F univ a b)
    (cy : ¬ Lone G c y) (ne : x ≠ y) : G.Adj x y := by
  by_contra no
  have s : ({x,y} : Finset V) ⊆ pool G F univ a b :=
    insert_subset i (singleton_subset_iff.mpr j)
  have q : SafeAt G c {x,y} := by rw [pair_comm]; exact safe_singleton cy cx
  have clique := lock _ (card_pair_eq_two_iff.mpr ne) (pool_exterior s)
    (safe_pool core s (nonedge_pair no)) q
  exact no (clique (by simp) (by simp) ne)

theorem Locked.unique (lock : Locked G F b a c z) (core : Core G F)
    (hk : G.CliqueFree 4) (bz : F.Adj b z)
    (i : x ∈ pool G F univ a b) (cx : ¬ G.Adj c x)
    (j : y ∈ pool G F univ c b) (ay : ¬ G.Adj a y)
    {v : V} (k : v ∈ pool G F univ a b) (cv : ¬ G.Adj c v) : v = x := by
  have triangle {u} (p : u ∈ pool G F univ a b) (cu : ¬ G.Adj c u) :
      G.Adj z u ∧ G.Adj z y ∧ G.Adj u y := by
    obtain ⟨n,e,l,r⟩ := cross_wings core p cu j ay
    have clique := lock _ n e l r
    have zu : z ≠ u := fun eq => (mem_pool.mp p).2.2 (eq ▸ core.1 bz)
    have zy : z ≠ y := fun eq => (mem_pool.mp j).2.2 (eq ▸ core.1 bz)
    exact ⟨clique (by simp) (by simp) zu,clique (by simp) (by simp) zy,
      clique (by simp) (by simp) (card_pair_eq_two_iff.mp n)⟩
  obtain ⟨zx,zy,xy⟩ := triangle i cx
  obtain ⟨zv,_,vy⟩ := triangle k cv
  by_contra ne
  have vx := lock.hits core k cv i (fun f => cx f.1) ne
  exact (neighborhood_free G hk univ z).1 (mem_N.mpr zv) (mem_N.mpr zx)
    (mem_N.mpr zy) vx vy xy

theorem Locked.common (lock : Locked G F b a c z) (core : Core G F)
    (hk : G.CliqueFree 4) (i : x ∈ pool G F univ a b) (cx : ¬ G.Adj c x) :
    (pool G F univ a b ∩ pool G F univ c b).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro u v m n
  obtain ⟨p,q⟩ := mem_inter.mp m
  obtain ⟨r,s⟩ := mem_inter.mp n
  have hit {w} (l : w ∈ pool G F univ a b) (t : w ∈ pool G F univ c b) : G.Adj x w := by
    have cw := (mem_pool.mp t).2.1
    exact lock.hits core i cx l (core.not_lone cw) (fun eq => cx (eq.symm ▸ core.1 cw))
  have no : ¬ G.Adj u v := (neighborhood_free G hk univ a).1
    (mem_N.mpr (core.1 (mem_pool.mp i).2.1)) (mem_N.mpr (core.1 (mem_pool.mp p).2.1))
    (mem_N.mpr (core.1 (mem_pool.mp r).2.1)) (hit p q) (hit r s)
  by_contra ne
  have left : ({u,v} : Finset V) ⊆ pool G F univ a b :=
    insert_subset p (singleton_subset_iff.mpr r)
  have right : ({u,v} : Finset V) ⊆ pool G F univ c b :=
    insert_subset q (singleton_subset_iff.mpr s)
  have ind := nonedge_pair no
  have clique := lock _ (card_pair_eq_two_iff.mpr ne) (pool_exterior left)
    (safe_pool core left ind) (safe_pool core right ind)
  exact no (clique (by simp) (by simp) ne)

end Erdos151.ActiveCuts

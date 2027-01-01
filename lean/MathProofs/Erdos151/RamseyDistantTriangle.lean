import MathProofs.Erdos151.RamseyRetainedPair

/-! A center with at least eight live neighbors can start the coloring
unless three other such vertices form a triangle outside its closed
neighborhood. In that case anchor at one triangle vertex, keeping
a second and all nonneighbors, including the original center. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G : SimpleGraph V} {R L : Finset V} {x y z : V}

/-- One end of a link edge has at least three nonneighbors in the
link, so it belongs to an independent triple there. -/
theorem link_keep_three (tf : TriangleFreeOn G L) (size : 8 ≤ L.card)
    (i : y ∈ L) (j : z ∈ L) (e : G.Adj y z) :
    ∃ J ⊆ L, J.card = 3 ∧ Independent G J ∧ (y ∈ J ∨ z ∈ J) := by
  have sep : Disjoint (neighborsIn G L y) (neighborsIn G L z) := by
    apply disjoint_left.mpr
    intro w a b
    exact tf i j (mem_neighbors.mp a).1 e (mem_neighbors.mp a).2 (mem_neighbors.mp b).2
  have bound := card_le_card (show neighborsIn G L y ∪ neighborsIn G L z ⊆ L from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint sep] at bound
  have pick {w : V} (m : w ∈ L) (room : 3 ≤ (dual G L w).card) :
      ∃ J ⊆ L, J.card = 3 ∧ Independent G J ∧ w ∈ J := by
    have s : dual G L w ⊆ L := sdiff_subset
    obtain ⟨I,a,n,f⟩ := pair_of_three (G := G) (R := dual G L w)
      (fun _ _ _ p q r => tf (s p) (s q) (s r)) room
    have out : w ∉ I := fun u => (mem_dual.mp (a u)).2.1 rfl
    exact ⟨insert w I,insert_subset m (a.trans s),by rw [card_insert_of_notMem out,n],
      f.insert_of (fun _ u => (mem_dual.mp (a u)).2.2),mem_insert_self _ _⟩
  by_cases h : 3 ≤ (dual G L y).card
  · obtain ⟨J,s,n,f,u⟩ := pick i h
    exact ⟨J,s,n,f,.inl u⟩
  have := dual_size (G := G) i
  have := dual_size (G := G) j
  obtain ⟨J,s,n,f,u⟩ := pick j (by omega)
  exact ⟨J,s,n,f,.inr u⟩

def remote (G : SimpleGraph V) (R : Finset V) (x : V) :=
  (dual G R x).filter fun v => 8 ≤ (liveLink G R v).card

variable [Fintype V]

theorem quiet_remote (hk : G.CliqueFree 4) (u : x ∈ R)
    (tf : TriangleFreeOn G (remote G R x)) : Quiet G R x := by
  have s : remote G R x ⊆ dual G R x := filter_subset _ _
  have start : QuietAt G R {x} := by
    refine quiet_blocks (Z := {x}) hk tf (neighborhood_free G hk R x).1
      (union_subset (singleton_subset_iff.mpr u)
        (union_subset (s.trans sdiff_subset) (filter_subset _ _))) ?_ ?_ ?_
    · intro v i j
      rw [mem_singleton.mp i] at j
      exact (mem_union.mp j).elim (fun a => (mem_dual.mp (s a)).2.1 rfl)
        (fun a => (mem_neighbors.mp a).2.ne rfl)
    · intro v i
      rw [mem_singleton.mp i]
      exact .inr (Subset.refl _)
    intro w i out
    by_contra! big
    have m : w ∈ dual G R x := mem_dual.mpr ⟨i,
      fun eq => out (mem_union_left _ (mem_singleton.mpr eq)),
      fun e => out (mem_union_right _ (mem_union_right _ (mem_neighbors.mpr ⟨i,e⟩)))⟩
    exact out (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨m,big⟩)))
  obtain ⟨A,B,c,no⟩ := start
  exact ⟨A,B,c,no x (mem_singleton_self _)⟩

omit [Fintype V] in
theorem remote_cut (hk : G.CliqueFree 4) (u : x ∈ R)
    (nt : ¬ TriangleFreeOn G (remote G R x)) :
    ∃ a ∈ R, ∃ S ⊆ R, Legal G {a} S ∧
      S.card + (neighborsIn G R a).card + 1 = R.card + 3 ∧
      x ∈ S ∧ ∃ v ∈ S, v ≠ x ∧ ¬ G.Adj x v ∧ 8 ≤ (liveLink G R v).card := by
  unfold TriangleFreeOn at nt
  push Not at nt
  obtain ⟨a,b,c,i,j,k,ab,ac,bc⟩ := nt
  obtain ⟨ia,big⟩ := mem_filter.mp i
  obtain ⟨m,ne,no⟩ := mem_dual.mp ia
  have left : b ∈ liveLink G R a := mem_sdiff.mpr
    ⟨mem_neighbors.mpr ⟨(mem_dual.mp (mem_filter.mp j).1).1,ab⟩,
      fun h => (mem_filter.mp h).2.2 ⟨c,ac,bc⟩⟩
  have right : c ∈ liveLink G R a := mem_sdiff.mpr
    ⟨mem_neighbors.mpr ⟨(mem_dual.mp (mem_filter.mp k).1).1,ac⟩,
      fun h => (mem_filter.mp h).2.2 ⟨b,ab,bc.symm⟩⟩
  have sub : liveLink G R a ⊆ neighborsIn G R a := sdiff_subset
  have tf : TriangleFreeOn G (liveLink G R a) :=
    fun _ _ _ p q r => (neighborhood_free G hk R a).1 (sub p) (sub q) (sub r)
  obtain ⟨J,t,n,f,side⟩ := link_keep_three tf big left right bc
  obtain ⟨s,l,size⟩ := keep_live m t f
  rw [n] at size
  refine ⟨a,m,_,s,l,size,mem_union_left _ (mem_dual.mpr ⟨u,ne.symm,fun e => no e.symm⟩),?_⟩
  have hit : ∃ v ∈ J, v ∈ remote G R x := side.elim (fun h => ⟨b,h,j⟩) (fun h => ⟨c,h,k⟩)
  obtain ⟨v,p,q⟩ := hit
  obtain ⟨d,high⟩ := mem_filter.mp q
  exact ⟨v,mem_union_right _ p,(mem_dual.mp d).2.1,(mem_dual.mp d).2.2,high⟩

set_option maxHeartbeats 800000 in
/-- The two high vertices in the smaller residual each have at most
k-5 lone neighbors. The two Ramsey tests concern independent sets
of sizes k+3 on the original residual and k+1 after the anchor. -/
theorem lower_live {k m r t : ℕ} (hk : G.CliqueFree 4)
    (first : ∀ S : Finset V, RamseyOn S r (k+3))
    (second : ∀ S : Finset V, RamseyOn S t (k+1))
    (step : ∀ S : Finset V, m ≤ S.card → ¬ FreeIn G S (k+3) →
      ∀ w ∈ S, (liveLink G S w).card ≤ 7)
    (n : m + k + 1 ≤ R.card) (one : r + k < R.card + 5) (two : t + 2*k ≤ m + 8)
    (bad : ¬ FreeIn G R (k+4)) : ∀ w ∈ R, (liveLink G R w).card ≤ 7 := by
  intro w i
  by_contra! big
  have cap := degree_cap (k := k+3) hk bad
  have few {v : V} (high : 8 ≤ (liveLink G R v).card) :
      (R.filter (Lone G v)).card + 5 ≤ k := by
    have := live_size G R v
    have := cap v
    omega
  have nt : ¬ TriangleFreeOn G (remote G R w) := by
    intro tf
    have := quiet_degree (k := k+2) bad first i (quiet_remote hk i tf)
    have := few big
    omega
  obtain ⟨a,j,S,s,l,size,p,v,q,ne,no,high⟩ := remote_cut hk i nt
  have smaller : ¬ FreeIn G S (k+3) := fun h => bad (free_anchor j s l h)
  have room : m ≤ S.card := by have := cap a; omega
  have := lone_pair_bound (k := k) hk smaller second (step S room smaller) p q ne.symm no
  have cost (z) (b : 8 ≤ (liveLink G R z).card) :
      (S.filter (Lone G z)).card + 5 ≤ k := by
    have := card_le_card (filter_subset_filter (Lone G z) s)
    have := few b
    omega
  have := cost w big
  have := cost v high
  omega

end Erdos151.ActiveCuts

import MathProofs.Erdos151.RamseyActiveLinks

/-! Force the entire link into one augmented color after removing its
center. A second triangle on any added edge would violate rigidity. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G F A B : SimpleGraph V} {R : Finset V} {x : V}

def addLink (G F A : SimpleGraph V) (R : Finset V) (x : V) : SimpleGraph V where
  Adj y z := (augment G A).Adj y z ∨ (inside G (neighborsIn F R x)).Adj y z
  symm := ⟨fun _ _ e => e.imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm⟩
  loopless := ⟨fun _ e => e.elim (fun h => h.ne rfl) (fun h => h.ne rfl)⟩

theorem addLink_free (sub : F ≤ G) (c : GoodOn G R A B) (u : x ∈ R)
    (r : Rigid G F R 4) : TriangleFreeOn (addLink G F A R x) (R.erase x) := by
  have le : addLink G F A R x ≤ G :=
    fun _ _ e => e.elim (fun h => augment_le c.red h) (fun h => h.1)
  have old {y z w} (i : w ∈ R.erase x) (e : (addLink G F A R x).Adj y z)
      (a : (addLink G F A R x).Adj y w) (b : (addLink G F A R x).Adj z w) :
      (augment G A).Adj y z := by
    rcases e with ok|⟨g,h,j⟩
    · exact ok
    obtain ⟨my,xy⟩ := mem_neighbors.mp h
    obtain ⟨mz,xz⟩ := mem_neighbors.mp j
    have yz := r.closed my u mz xy.symm g (sub xz)
    have one : (neighborsIn G (neighborsIn G R y) z).card ≤ 1 :=
      (r.common my mz yz).le
    have px : x ∈ neighborsIn G (neighborsIn G R y) z :=
      mem_neighbors.mpr ⟨mem_neighbors.mpr ⟨u,(sub xy).symm⟩,(sub xz).symm⟩
    have pw : w ∈ neighborsIn G (neighborsIn G R y) z :=
      mem_neighbors.mpr ⟨mem_neighbors.mpr ⟨(mem_erase.mp i).2,le a⟩,le b⟩
    exact ((mem_erase.mp i).1 (card_le_one_iff.mp one pw px)).elim
  intro y z w i j k yz yw zw
  exact augmented_triangleFree c.red c.redFree (mem_erase.mp i).2 (mem_erase.mp j).2
    (mem_erase.mp k).2 (old k yz yw zw) (old j yw yz zw.symm) (old i zw yz.symm yw.symm)

variable [Fintype V]

theorem restore_center (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (c : GoodOn G R A B) (n : R.card = 35) (live : ActiveIn F R)
    (r : Rigid G F R 4) : FreeIn G R 9 := by
  obtain ⟨v,u,w,e⟩ := live
  let D := neighborsIn G univ v \ neighborsIn F univ v
  let U := R.erase v \ D
  have room : 30 ≤ U.card := by
    have a : D.card ≤ 4 := outside_four core hk bd e
    have b : (R.erase v ∩ D).card ≤ D.card := card_le_card inter_subset_right
    have split : U.card + (R.erase v ∩ D).card = (R.erase v).card :=
      card_sdiff_add_card_inter (R.erase v) D
    rw [card_erase_of_mem u, n] at split
    omega
  obtain ⟨T,s,t⟩ := exists_subset_card_eq room
  obtain ⟨I,i,size,ind⟩ := ramsey_eight_counting (R.erase v) _
    (addLink_free core.1 c u r) T (s.trans sdiff_subset) t
  have part : I ⊆ R := (i.trans (s.trans sdiff_subset)).trans (erase_subset _ _)
  have keep {z} (a : z ∈ {v} ∪ I) (g : G.Adj v z) : z ∈ neighborsIn F R v := by
    rcases mem_union.mp a with j|j
    · exact (g.ne (mem_singleton.mp j).symm).elim
    refine mem_neighbors.mpr ⟨part j,?_⟩
    by_contra no
    exact (mem_sdiff.mp (s (i j))).2 (mem_sdiff.mpr
      ⟨mem_neighbors.mpr ⟨mem_univ _,g⟩,fun p => no (mem_neighbors.mp p).2⟩)
  have legal : Legal G {v} I := by
    refine ⟨disjoint_singleton_left.mpr (fun a =>
      (mem_erase.mp (mem_sdiff.mp (s (i a))).1).1 rfl),?_⟩
    intro y h
    rw [mem_singleton] at h
    subst y
    refine ⟨fun z a l => core.not_lone (mem_neighbors.mp (keep a l.1)).2 l,?_⟩
    intro z p a b g
    obtain ⟨j,f⟩ := mem_neighbors.mp a
    obtain ⟨k,q⟩ := mem_neighbors.mp b
    have zI := (mem_union.mp j).resolve_left fun m => f.ne (mem_singleton.mp m).symm
    have pI := (mem_union.mp k).resolve_left fun m => q.ne (mem_singleton.mp m).symm
    exact ind zI pI (Or.inr ⟨g,keep j f,keep k q⟩)
  have free : Free G I := free_of_independent c part fun _ _ a b g => ind a b (Or.inl g)
  exact free_anchor (k := 8) u part legal ⟨I,Subset.refl _,size.ge,free⟩

theorem free35 (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (n : R.card = 35) (live : ActiveIn F R) : FreeIn G R 9 := by
  by_contra bad
  by_cases col : ColorableOn G R
  · obtain ⟨A,B,c⟩ := col
    have low (v) (a : v ∈ active F R) : 5 ≤ (neighborsIn G R v).card := by
      obtain ⟨u,w,e⟩ := mem_active.mp a
      have := lower_sum (k := 7) c bad ramsey_eight_counting u
      have := lone_four core hk bd e R
      omega
    have r := rigid_of_failure (k := 7) (m := 29) (t := 23) core hk bd bad
      (by decide) (by omega) (by decide) (by decide) low
      (fun _ _ sz a => free29 core hk bd sz a) (fun _ _ sz a => free23 core hk bd sz a)
    exact bad (restore_center core hk bd c n live r)
  obtain ⟨Q,h,supp⟩ := core_on col
  obtain ⟨v,w,e⟩ := h.edge
  obtain ⟨J,j,t,i⟩ := h.triple hk supp e
  have := degree_cap (k := 8) hk bad v
  obtain ⟨S,s,keep,size,l⟩ := anchor_residual (m := 29) h (supp e) j i (by omega) (by omega)
  exact bad (free_anchor (supp e) s l (free29 h hk bd size (retained j keep (by omega))))

end Erdos151.ActiveCuts

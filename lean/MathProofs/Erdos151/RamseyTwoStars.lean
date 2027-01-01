import MathProofs.Erdos151.RamseyQuietCuts

/-! Prescribing two stars at once. The starting red graph is the union
of two induced triangle-free subgraphs. No disjointness of their vertex
sets is required. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts

variable {V : Type*} {G : SimpleGraph V} {R P Q Z : Finset V} {x y : V}

variable [Fintype V]

set_option maxHeartbeats 800000 in
theorem quiet_blocks (hk : G.CliqueFree 4) (p : TriangleFreeOn G P)
    (q : TriangleFreeOn G Q) (s : Z ∪ (P ∪ Q) ⊆ R)
    (out : ∀ x ∈ Z, x ∉ P ∪ Q)
    (links : ∀ x ∈ Z, neighborsIn G R x ⊆ P ∨ neighborsIn G R x ⊆ Q)
    (low : ∀ w ∈ R, w ∉ Z ∪ (P ∪ Q) → (liveLink G R w).card ≤ 7) :
    QuietAt G R Z := by
  let H := inside G (Z ∪ (P ∪ Q))
  let A : SimpleGraph V := {
    Adj u v := G.Adj u v ∧ ((u ∈ P ∧ v ∈ P) ∨ (u ∈ Q ∧ v ∈ Q))
    symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.imp (fun h => ⟨h.2,h.1⟩) (fun h => ⟨h.2,h.1⟩)⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  let B : SimpleGraph V := {
    Adj u v := H.Adj u v ∧ ¬ A.Adj u v
    symm := ⟨fun _ _ e => ⟨e.1.symm,fun f => e.2 f.symm⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  have onPart {a b} (e : A.Adj a b) : a ∈ P ∪ Q :=
    mem_union.mpr (e.2.imp And.left And.left)
  have red : TriangleFreeOn A univ := by
    intro a b d _ _ _ ab ad bd
    have l (i : a ∈ P) (j : b ∈ P) (k : d ∈ P) := p i j k ab.1 ad.1 bd.1
    have r (i : a ∈ Q) (j : b ∈ Q) (k : d ∈ Q) := q i j k ab.1 ad.1 bd.1
    rcases ab.2 with i|i <;> rcases ad.2 with j|j <;> rcases bd.2 with k|k <;>
      first | exact l i.1 i.2 j.2 | exact r i.1 i.2 j.2 |
        exact l i.1 i.2 k.2 | exact r i.1 i.2 k.2 |
        exact l j.1 k.1 j.2 | exact r j.1 k.1 j.2
  have outside {a b d} (ab : B.Adj a b) (ad : B.Adj a d) (bd : B.Adj b d) :
      a ∈ P ∪ Q := by
    refine (mem_union.mp ab.1.2.1).resolve_left fun i => bd.2 ⟨bd.1.1,?_⟩
    have u : b ∈ neighborsIn G R a := mem_neighbors.mpr ⟨s ab.1.2.2,ab.1.1⟩
    have v : d ∈ neighborsIn G R a := mem_neighbors.mpr ⟨s ad.1.2.2,ad.1.1⟩
    exact (links a i).imp (fun t => ⟨t u,t v⟩) (fun t => ⟨t u,t v⟩)
  have blue : TriangleFreeOn B univ := by
    intro a b d _ _ _ ab ad bd
    rcases mem_union.mp (outside ab ad bd) with i|i <;>
      rcases mem_union.mp (outside ab.symm bd ad) with j|j <;>
      rcases mem_union.mp (outside ad.symm bd.symm ab) with k|k <;>
      first | exact ab.2 ⟨ab.1.1,.inl ⟨i,j⟩⟩ | exact ab.2 ⟨ab.1.1,.inr ⟨i,j⟩⟩ |
        exact ad.2 ⟨ad.1.1,.inl ⟨i,k⟩⟩ | exact ad.2 ⟨ad.1.1,.inr ⟨i,k⟩⟩ |
        exact bd.2 ⟨bd.1.1,.inl ⟨j,k⟩⟩ | exact bd.2 ⟨bd.1.1,.inr ⟨j,k⟩⟩
  have start : QuietAt G (Z ∪ (P ∪ Q)) Z :=
    ⟨A,B,⟨fun _ _ e => ⟨e.1,mem_union_right _ (onPart e),mem_union_right _ (onPart e.symm)⟩,
      fun _ _ e => e.1,red,blue,fun _ _ _ _ e => or_iff_not_imp_left.mpr fun h => ⟨e,h⟩,
      fun _ _ _ _ e f => f.2 e⟩,fun v i _ e => out v i (onPart e)⟩
  refine start.grow hk subset_union_left s ?_ low
  intro v i
  rcases links v i with a|a
  · exact (a.trans subset_union_left).trans subset_union_right
  exact (a.trans subset_union_right).trans subset_union_right

theorem quiet_two (hk : G.CliqueFree 4) (u : x ∈ R) (v : y ∈ R) (no : ¬ G.Adj x y)
    (low : ∀ w ∈ R, (liveLink G R w).card ≤ 7) : QuietAt G R {x,y} := by
  refine quiet_blocks (Z := {x,y}) hk (neighborhood_free G hk R x).1 (neighborhood_free G hk R y).1
    (union_subset (insert_subset u (singleton_subset_iff.mpr v))
      (union_subset (filter_subset _ _) (filter_subset _ _))) ?_ ?_ (fun w i _ => low w i)
  · intro w i j
    simp only [mem_insert,mem_singleton] at i
    rcases i with rfl|rfl <;> rcases mem_union.mp j with a|a
    · exact (mem_neighbors.mp a).2.ne rfl
    · exact no (mem_neighbors.mp a).2.symm
    · exact no (mem_neighbors.mp a).2
    exact (mem_neighbors.mp a).2.ne rfl
  intro w i
  simp only [mem_insert,mem_singleton] at i
  rcases i with rfl|rfl
  · exact .inl (Subset.refl _)
  exact .inr (Subset.refl _)

theorem quiet_exceptional (hk : G.CliqueFree 4) (u : x ∈ Z) (s : Z ⊆ R)
    (tf : TriangleFreeOn G Z) (low : ∀ w ∈ R, w ∉ Z → (liveLink G R w).card ≤ 7) :
    Quiet G R x := by
  have p : TriangleFreeOn G (Z.erase x) := fun _ _ _ i j k =>
    tf (mem_erase.mp i).2 (mem_erase.mp j).2 (mem_erase.mp k).2
  have a : QuietAt G R {x} := by
    apply quiet_blocks hk p (neighborhood_free G hk R x).1
      (union_subset (singleton_subset_iff.mpr (s u))
        (union_subset ((erase_subset _ _).trans s) (filter_subset _ _)))
    · intro w i
      rw [mem_singleton.mp i]
      exact fun j => (mem_union.mp j).elim (notMem_erase _ _)
        (fun m => (mem_neighbors.mp m).2.ne rfl)
    · intro w i
      rw [mem_singleton.mp i]
      exact .inr (Subset.refl _)
    intro w i j
    apply low w i
    intro m
    by_cases e : w = x
    · exact j (mem_union_left _ (mem_singleton.mpr e))
    exact j (mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨e,m⟩)))
  obtain ⟨A,B,c,n⟩ := a
  exact ⟨A,B,c,n x (mem_singleton_self _)⟩

end Erdos151.ActiveCuts

import MathProofs.Erdos151.RamseySix41Shape
import MathProofs.Erdos151.RamseySix41Frame

/-! For a full group at equality the two end leaves of the path
together see at most two vertices. Each endpoint of the separate
edge must therefore see a vertex that neither leaf sees. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a : Fin 6}
  {x f y l u v : Point} {P : Finset Point}

private theorem Frame.remaining (r : Frame A L x f y l u v) {s t : Point}
    (i : s ∈ blank L) (j : t ∈ blank L) (e : A.Adj s t)
    (sx : s ≠ x) (tx : t ≠ x) (sl : s ≠ l) (tl : t ≠ l) :
    (s = u ∧ t = v) ∨ (s = v ∧ t = u) := by
  have cases' {b c : Point} (m : b ∈ blank L) (n : c ∈ blank L) (adj : A.Adj b c)
      (bx : b ≠ x) (cx : c ≠ x) (bl : b ≠ l) :
      b = y ∨ (b = u ∧ c = v) ∨ (b = v ∧ c = u) := by
    have only {z : Point} (k : b ∈ ({f,l,u,v} : Finset Point)) (w : z ∈ blank L)
        (h : A.Adj b z) : c = z :=
      card_le_one_iff.mp (r.leaf b k).le (mem_neighbors.mpr ⟨n,adj⟩)
        (mem_neighbors.mpr ⟨w,h⟩)
    rw [r.eq] at m
    simp only [mem_insert,mem_singleton] at m
    rcases m with bad|rfl|rfl|bad|rfl|rfl
    · exact (bx bad).elim
    · exact (cx (only (by simp) (by rw [r.eq]; simp) r.xf.symm)).elim
    · exact .inl rfl
    · exact (bl bad).elim
    · exact .inr (.inl ⟨rfl,only (by simp) (by rw [r.eq]; simp) r.uv⟩)
    exact .inr (.inr ⟨rfl,only (by simp) (by rw [r.eq]; simp) r.uv.symm⟩)
  rcases cases' i j e sx tx sl with h|h
  · rcases cases' j i e.symm tx sx tl with k|⟨k,m⟩|⟨k,m⟩
    · exact (e.ne (h.trans k.symm)).elim
    · exact .inr ⟨m,k⟩
    exact .inl ⟨m,k⟩
  exact h

private theorem Full.reflect (h : Full A (blank L) P) (r : Frame A L x f y l u v)
    (xy : A.Adj x y) (i : f ∈ blank L \ singles A (blank L) P) :
    neighborsIn A P l ⊆ neighborsIn A P f := by
  obtain ⟨b,m,c,n,e,fb,fc,eq⟩ := h.owner_edge i
  by_contra miss
  have bx : b ≠ x := by intro k; rw [k] at fb; exact fb r.xf.symm
  have cx : c ≠ x := by intro k; rw [k] at fc; exact fc r.xf.symm
  have bl : b ≠ l := by intro k; apply miss; rw [eq,k]; exact subset_union_left
  have cl : c ≠ l := by intro k; apply miss; rw [eq,k]; exact subset_union_right
  have one := r.remaining (mem_filter.mp m).1 (mem_filter.mp n).1 e bx cx bl cl
  have uv : u ∈ singles A (blank L) P ∧ v ∈ singles A (blank L) P := by
    rcases one with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨m,n⟩
    exact ⟨n,m⟩
  obtain ⟨z,j,ne⟩ := exists_mem_ne (show 1 < (blank L \ singles A (blank L) P).card by
    rw [card_sdiff_of_subset (show singles A (blank L) P ⊆ blank L from filter_subset _ _),
      h.six,h.count.1]
    decide) f
  obtain ⟨d,w,g,q,edge,zd,zg,eq'⟩ := h.owner_edge j
  obtain ⟨inside,out⟩ := mem_sdiff.mp j
  have avoid {a : Point} (ma : a ∈ singles A (blank L) P) (no : ¬ A.Adj z a) :
      a ≠ y ∧ a ≠ f := by
    refine ⟨?_,fun k => (mem_sdiff.mp i).2 (k ▸ ma)⟩
    intro k
    rw [k] at no ma
    have loc := inside
    rw [r.eq] at loc
    simp only [mem_insert,mem_singleton] at loc
    rcases loc with rfl|bad|rfl|rfl|rfl|rfl
    · exact no xy
    · exact ne bad
    · exact out ma
    · exact no r.yl.symm
    · exact out uv.1
    exact out uv.2
  have wd := avoid w zd
  have qg := avoid q zg
  have two := r.reverse.remaining (mem_filter.mp w).1 (mem_filter.mp q).1 edge
    wd.1 qg.1 wd.2 qg.2
  apply h.different i j ne.symm
  rw [eq,eq']
  rcases one with ⟨s,t⟩|⟨s,t⟩ <;> rcases two with ⟨k,m'⟩|⟨k,m'⟩ <;>
    rw [s,t,k,m'] <;> first | rfl | exact union_comm _ _

theorem full_avoid (p : SixBudget A L) (four : (group L a).card = 4)
    (price : links A (blank L) (group L a) = 8)
    (r : Frame A L x f y l u v) (xy : A.Adj x y) :
    ∃ w ∈ group L a, A.Adj u w ∧ ¬ A.Adj f w ∧ ¬ A.Adj l w := by
  have h : Full A (blank L) (group L a) :=
    ⟨(p.private_part a).1,blank_disjoint L a,(p.private_part a).2,p.six,four,price⟩
  let R := neighborsIn A (group L a) f ∪ neighborsIn A (group L a) l
  have small : R.card ≤ 2 := by
    by_cases i : f ∈ singles A (blank L) (group L a)
    · by_cases j : l ∈ singles A (blank L) (group L a)
      · exact (card_union_le _ _).trans (Nat.add_le_add (mem_filter.mp i).2.le (mem_filter.mp j).2.le)
      have k : l ∈ blank L \ singles A (blank L) (group L a) :=
        mem_sdiff.mpr ⟨by rw [r.eq]; simp,j⟩
      exact (card_le_card (union_subset (h.reflect r.reverse xy.symm k) (Subset.refl _))).trans
        (h.count.2.2 l k).le
    have k : f ∈ blank L \ singles A (blank L) (group L a) :=
      mem_sdiff.mpr ⟨by rw [r.eq]; simp,i⟩
    exact (card_le_card (union_subset (Subset.refl _) (h.reflect r xy k))).trans (h.count.2.2 f k).le
  by_contra no
  have t := r.triple p
  have big := h.hall (R := R) t.sub t.ind
    (union_subset (filter_subset _ _) (filter_subset _ _)) (by
      intro z m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact subset_union_left
      · exact subset_union_right
      intro w k
      obtain ⟨j,e⟩ := mem_neighbors.mp k
      by_contra bad
      exact no ⟨w,j,e,fun g => bad (mem_union_left _ (mem_neighbors.mpr ⟨j,g⟩)),
        fun g => bad (mem_union_right _ (mem_neighbors.mpr ⟨j,g⟩))⟩)
  rw [t.size] at big
  omega

end Erdos151.MarkSums.SixBlanks.PairCut

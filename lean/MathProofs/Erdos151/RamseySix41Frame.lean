import MathProofs.Erdos151.RamseySix41Leaves

/-! Separate three disjoint blank edges, whose only possible
additional edge is between their first two centers. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x y z u v w d f l : Point}

structure Frame (A : SimpleGraph Point) (L : Point → Label)
    (x f y l u v : Point) : Prop where
  eq : blank L = {x,f,y,l,u,v}
  xf : A.Adj x f
  yl : A.Adj y l
  uv : A.Adj u v
  leaf : ∀ z ∈ ({f,l,u,v} : Finset Point), deg A L z = 1

theorem Frame.reverse (r : Frame A L x f y l u v) : Frame A L y l x f u v :=
  ⟨r.eq.trans (by ext; simp only [mem_insert,mem_singleton]; tauto),r.yl,r.xf,r.uv,
    by simpa only [insert_comm l f] using r.leaf⟩

theorem Frame.turn (r : Frame A L x f y l u v) : Frame A L x f y l v u :=
  ⟨r.eq.trans (by rw [pair_comm u v]),r.xf,r.yl,r.uv.symm,
    by rw [pair_comm v u]; exact r.leaf⟩

theorem Frame.diff (r : Frame A L x f y l u v) (p : SixBudget A L) :
    x ≠ f ∧ x ≠ y ∧ x ≠ l ∧ x ≠ u ∧ x ≠ v ∧ f ≠ y ∧ f ≠ l ∧ f ≠ u ∧
    f ≠ v ∧ y ≠ l ∧ y ≠ u ∧ y ≠ v ∧ l ≠ u ∧ l ≠ v ∧ u ≠ v := by
  have size := p.six
  rw [r.eq] at size
  have step {s : Finset Point} {z : Point} (n : ℕ) (m : (insert z s).card = n + 1)
      (cap : s.card ≤ n) : z ∉ s ∧ s.card = n := by
    by_cases i : z ∈ s
    · rw [insert_eq_of_mem i] at m
      omega
    rw [card_insert_of_notMem i] at m
    exact ⟨i,by omega⟩
  have c (z : Point) (s : Finset Point) := card_insert_le z s
  have := c x {f,y,l,u,v}
  have := c f {y,l,u,v}
  have := c y {l,u,v}
  have := c l {u,v}
  have := c u {v}
  have := card_singleton v
  obtain ⟨a,m⟩ := step 5 size (by omega)
  obtain ⟨b,m⟩ := step 4 m (by omega)
  obtain ⟨c,m⟩ := step 3 m (by omega)
  obtain ⟨d,m⟩ := step 2 m (by omega)
  simp only [mem_insert,mem_singleton,not_or] at a b c d
  have := r.uv.ne
  tauto

theorem Frame.cross (r : Frame A L x f y l u v) (p : SixBudget A L)
    (k : z = y ∨ z = l) : Three A L f z u := by
  obtain ⟨_,_,_,_,_,fy,fl,fu,_,_,yu,yv,lu,lv,_⟩ := r.diff p
  have fz : f ≠ z := by rcases k with rfl|rfl <;> assumption
  have zu : z ≠ u := by rcases k with rfl|rfl <;> assumption
  have zv : z ≠ v := by rcases k with rfl|rfl <;> assumption
  have fno (a) (n : a ∈ blank L) (ne : x ≠ a) (edge : A.Adj f a) : False :=
    ne (card_le_one_iff.mp (r.leaf f (by simp)).le
      (mem_neighbors.mpr ⟨by rw [r.eq]; simp,r.xf.symm⟩) (mem_neighbors.mpr ⟨n,edge⟩))
  have i : z ∈ blank L := by rw [r.eq]; rcases k with rfl|rfl <;> simp
  have n : x ≠ z := by
    obtain ⟨_,xy,xl,_⟩ := r.diff p
    rcases k with rfl|rfl <;> assumption
  have e : ¬ A.Adj z u := fun h => zv (card_le_one_iff.mp (r.leaf u (by simp)).le
    (mem_neighbors.mpr ⟨i,h.symm⟩) (mem_neighbors.mpr ⟨by rw [r.eq]; simp,r.uv⟩))
  have j : u ∈ blank L := by rw [r.eq]; simp
  have xu := (r.diff p).2.2.2.1
  refine ⟨insert_subset (by rw [r.eq]; simp) (pair_inside i j),?_,?_⟩
  · have pair : Independent A {z,u} := by
      intro a b m t h
      simp only [mem_insert,mem_singleton] at m t
      rcases m with rfl|rfl <;> rcases t with rfl|rfl
      · exact h.ne rfl
      · exact e h
      · exact e h.symm
      exact h.ne rfl
    apply pair.insert_with
    intro a m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact fno _ i n
    exact fno _ j xu
  rw [card_insert_of_notMem (by simp [fz,fu]),card_pair_eq_two_iff.mpr zu]

theorem Frame.triple (r : Frame A L x f y l u v) (p : SixBudget A L) :
    Three A L f l u := r.cross p (.inr rfl)

end Erdos151.MarkSums.SixBlanks.PairCut

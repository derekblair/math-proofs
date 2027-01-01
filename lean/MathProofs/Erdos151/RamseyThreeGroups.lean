import MathProofs.Erdos151.RamseyTopPairs

/-! Three independent groups of size four with a perfect matching
between each pair in a triangle-free graph have an independent six.
Two first-group vertices can be chosen with no three-edge path through
the other two groups between them, in either direction. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S A B C : Finset V}

theorem Independent.combine (s : Independent G A) (t : Independent G B)
    (no : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : Independent G (A ∪ B) := by
  intro x y a b e
  rcases mem_union.mp a with m|m <;> rcases mem_union.mp b with n|n
  · exact s m n e
  · exact no _ m _ n e
  · exact no _ n _ m e.symm
  · exact t m n e

def Paired (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ x ∈ A, (neighborsIn G B x).card = 1

theorem Paired.next (p : Paired G A B) {x} (m : x ∈ A) :
    ∃ y ∈ B, G.Adj x y := by
  obtain ⟨y,u⟩ := card_pos.mp (show 0 < (neighborsIn G B x).card by rw [p x m]; decide)
  exact ⟨y,mem_neighbors.mp u⟩

theorem Paired.eq (p : Paired G A B) {x y z} (m : x ∈ A)
    (a : y ∈ B) (b : z ∈ B) (e : G.Adj x y) (f : G.Adj x z) : y = z :=
  card_le_one_iff.mp (p x m).le (mem_neighbors.mpr ⟨a,e⟩) (mem_neighbors.mpr ⟨b,f⟩)

theorem three_groups (tri : TriangleFreeOn G S) (s : A ⊆ S) (t : B ⊆ S) (u : C ⊆ S)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (a : Independent G A) (b : Independent G B) (c : Independent G C)
    (n : A.card = 4) (k : B.card = 4)
    (p : Paired G A B) (q : Paired G B C) (r : Paired G C A)
    (p' : Paired G B A) (q' : Paired G C B) (r' : Paired G A C) :
    ∃ I ⊆ A ∪ B ∪ C, I.card = 6 ∧ Independent G I := by
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,j,e⟩ := p.next m
  obtain ⟨z,l,f⟩ := q.next j
  obtain ⟨x₁,m₁,g⟩ := r.next l
  obtain ⟨z₁,l₁,e₁⟩ := r'.next m
  obtain ⟨y₁,j₁,f₁⟩ := q'.next l₁
  obtain ⟨x₂,m₂,g₁⟩ := p'.next j₁
  have small : ({x,x₁,x₂} : Finset V).card ≤ 3 := by
    have := card_insert_le x ({x₁,x₂} : Finset V)
    have h₂ := card_insert_le x₁ ({x₂} : Finset V)
    rw [card_singleton] at h₂
    omega
  obtain ⟨w,d⟩ := not_subset.mp (show ¬ A ⊆ {x,x₁,x₂} from fun sub =>
    (show ¬ A.card ≤ ({x,x₁,x₂} : Finset V).card by omega) (card_le_card sub))
  obtain ⟨mw,avoid⟩ := d
  simp only [mem_insert,mem_singleton,not_or] at avoid
  obtain ⟨y',j',e'⟩ := p.next mw
  obtain ⟨z',l',f'⟩ := q.next j'
  have yy : y ≠ y' := fun eq => avoid.1 (p'.eq j' mw m e'.symm (eq ▸ e.symm))
  have zz : z ≠ z' := fun eq => yy (q'.eq l' j j' (eq ▸ f.symm) f'.symm)
  let X : Finset V := {x,w}
  let Y := B \ {y,y'}
  let Z : Finset V := {z,z'}
  have xs : X ⊆ A := insert_subset m (singleton_subset_iff.mpr mw)
  have ys : Y ⊆ B := sdiff_subset
  have zs : Z ⊆ C := insert_subset l (singleton_subset_iff.mpr l')
  have xy (i) (a₁ : i ∈ X) (j₂) (b₁ : j₂ ∈ Y) (adj : G.Adj i j₂) : False := by
    obtain ⟨v,h⟩ := mem_sdiff.mp b₁
    rcases mem_insert.mp a₁ with rfl|a₂
    · exact h (mem_insert.mpr (.inl (p.eq m v j adj e)))
    rw [mem_singleton.mp a₂] at adj
    exact h (mem_insert.mpr (.inr (mem_singleton.mpr (p.eq mw v j' adj e'))))
  have xz (i) (a₁ : i ∈ X) (j₂) (c₁ : j₂ ∈ Z) (adj : G.Adj i j₂) : False := by
    simp only [X,Z,mem_insert,mem_singleton] at a₁ c₁
    rcases a₁ with rfl|rfl <;> rcases c₁ with rfl|rfl
    · exact tri (t j) (s m) (u l) e.symm f adj
    · have v := r'.eq m l' l₁ adj e₁
      have v' := q'.eq l₁ j' j₁ (v ▸ f'.symm) f₁
      exact avoid.2.2 (p'.eq j₁ mw m₂ (v' ▸ e'.symm) g₁)
    · exact avoid.2.1 (r.eq l mw m₁ adj.symm g)
    · exact tri (t j') (s mw) (u l') e'.symm f' adj
  have yz (i) (b₁ : i ∈ Y) (j₂) (c₁ : j₂ ∈ Z) (adj : G.Adj i j₂) : False := by
    obtain ⟨v,h⟩ := mem_sdiff.mp b₁
    simp only [Z,mem_insert,mem_singleton] at c₁
    rcases c₁ with rfl|rfl
    · exact h (mem_insert.mpr (.inl (q'.eq l v j adj.symm f.symm)))
    exact h (mem_insert.mpr (.inr (mem_singleton.mpr (q'.eq l' v j' adj.symm f'.symm))))
  refine ⟨X ∪ Y ∪ Z,union_subset_union (union_subset_union xs ys) zs,?_,?_⟩
  · have sub : ({y,y'} : Finset V) ⊆ B := insert_subset j (singleton_subset_iff.mpr j')
    rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨(ac.mono_left xs).mono_right zs,(bc.mono_left ys).mono_right zs⟩),
      card_union_of_disjoint ((ab.mono_left xs).mono_right ys)]
    unfold X Y Z
    rw [card_sdiff_of_subset sub,card_pair_eq_two_iff.mpr yy,k,
      card_pair_eq_two_iff.mpr (Ne.symm avoid.1),card_pair_eq_two_iff.mpr zz]
  · apply ((a.subset xs).combine (b.subset ys) xy).combine (c.subset zs)
    intro i v
    exact (mem_union.mp v).elim (xz i) (yz i)

end Erdos151

import MathProofs.Erdos151.Core

/-! A reduction on the same vertex set. In each four-clique Q choose
an edge whose common neighbors outside Q are adjacent to all of Q.
In a minimal spanning subgraph that still obstructs each original
maximal clique, no such four-clique can survive. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G H : SimpleGraph V} {C Q S : Finset V} {x y : V}

/-- A pair determines Q inside every maximal clique through the pair. -/
def Determined (G : SimpleGraph V) (Q : Finset V) : Prop :=
  ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧
    ∀ z ∈ Q, ∀ w, G.Adj x w → G.Adj y w → z ≠ w → G.Adj z w

def FourCliqueCondition (G : SimpleGraph V) : Prop :=
  ∀ Q : Finset V, G.IsNClique 4 Q → Determined G Q

/-- Each nonsingleton maximal clique of G still contains a triangle
or a lone edge in H. Maximality always refers to G. -/
def KeepsCliques (G H : SimpleGraph V) : Prop :=
  ∀ C : Finset V, 2 ≤ C.card → G.IsClique (C : Set V) →
    (∀ z, (∀ w ∈ C, G.Adj z w) → z ∈ C) → ¬ Free H C

def HasReduction (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H.CliqueFree 4 ∧ KeepsCliques G H

theorem keeps_self [Fintype V] (G : SimpleGraph V) : KeepsCliques G G := by
  intro C n clique maximal free
  obtain ⟨x,i,j⟩ := transversal_of_free G free C n clique maximal
  exact (mem_sdiff.mp j).2 i

theorem KeepsCliques.transversal [Fintype V] (keep : KeepsCliques G H)
    (free : Free H S) : Transversal G (univ \ S) := by
  intro C n clique maximal
  by_contra none
  have sub : C ⊆ S := by
    intro x i
    by_contra out
    exact none ⟨x,i,mem_sdiff.mpr ⟨mem_univ _,out⟩⟩
  exact keep C n clique maximal
    ⟨fun _ _ _ i j k => free.1 (sub i) (sub j) (sub k),
     fun _ _ i j => free.2 (sub i) (sub j)⟩

/-- After erasing xy the three vertices of Q other than x still span a triangle. -/
theorem triangle_after_erase (h : H.IsNClique 4 Q) (i : x ∈ Q) (sub : Q ⊆ C) (y : V) :
    ¬ Free (withoutPair H x y) C := by
  intro free
  have size : (Q.erase x).card = 3 := by rw [card_erase_of_mem i,h.2]
  have edge {u v} (a : u ∈ Q.erase x) (b : v ∈ Q.erase x) (ne : u ≠ v) :
      (withoutPair H x y).Adj u v := by
    obtain ⟨p,m⟩ := mem_erase.mp a
    obtain ⟨q,n⟩ := mem_erase.mp b
    exact ⟨h.1 m n ne,fun e => e.elim (fun f => p f.1) (fun f => q f.2)⟩
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp size
  have ma : a ∈ Q.erase x := by rw [eq]; simp
  have mb : b ∈ Q.erase x := by rw [eq]; simp
  have mc : c ∈ Q.erase x := by rw [eq]; simp
  have part := (erase_subset x Q).trans sub
  exact free.1 (part ma) (part mb) (part mc) (edge ma mb ab) (edge ma mc ac) (edge mb mc bc)

theorem KeepsCliques.erase (keep : KeepsCliques G H) (sub : H ≤ G)
    (h : H.IsNClique 4 Q) (i : x ∈ Q) (j : y ∈ Q)
    (force : ∀ z ∈ Q, ∀ w, G.Adj x w → G.Adj y w → z ≠ w → G.Adj z w) :
    KeepsCliques G (withoutPair H x y) := by
  intro C n clique maximal free
  have miss : ¬ (x ∈ C ∧ y ∈ C) := by
    rintro ⟨u,v⟩
    refine triangle_after_erase h i ?_ y free
    intro z m
    by_contra out
    apply out
    apply maximal z
    intro w k
    have ne : z ≠ w := fun e => out (e.symm ▸ k)
    by_cases a : x = w
    · subst w
      exact sub (h.1 m i ne)
    by_cases b : y = w
    · subst w
      exact sub (h.1 m j ne)
    exact force z m w (clique u k a) (clique v k b) ne
  have old {a b} (u : a ∈ C) (v : b ∈ C) (e : H.Adj a b) : (withoutPair H x y).Adj a b := by
    refine ⟨e,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact miss ⟨u,v⟩
    exact miss ⟨v,u⟩
  apply keep C n clique maximal
  refine ⟨fun _ _ _ u v w a b c => free.1 u v w (old u v a) (old u w b) (old v w c),?_⟩
  intro a b u v lone
  apply free.2 u v
  exact ⟨old u v lone.1,fun ⟨z,p,q⟩ => lone.2 ⟨z,p.1,q.1⟩⟩

variable [Fintype V]

theorem FourCliqueCondition.reduce (p : FourCliqueCondition G) :
    HasReduction G := by
  obtain ⟨H,sub,minimal⟩ := exists_minimal_le_of_wellFoundedLT (KeepsCliques G) G (keeps_self G)
  refine ⟨H,sub,?_,minimal.1⟩
  intro Q h
  have host : G.IsNClique 4 Q := ⟨fun _ i _ j ne => sub (h.1 i j ne),h.2⟩
  obtain ⟨x,i,y,j,ne,force⟩ := p Q host
  have keep := minimal.1.erase sub h i j force
  have edge : (withoutPair H x y).Adj x y := minimal.2 keep withoutPair_le (h.1 i j ne)
  exact edge.2 (.inl ⟨rfl,rfl⟩)

/-- The reduction is independent of the size of the sought free set. -/
theorem HasReduction.transfer {k : ℕ} (r : HasReduction G)
    (free : ∀ H : SimpleGraph V, H ≤ G → H.CliqueFree 4 → HasFree H k) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - k ∧ Transversal G T := by
  obtain ⟨H,sub,hk,keep⟩ := r
  obtain ⟨S,size,safe⟩ := free H sub hk
  refine ⟨univ \ S,?_,keep.transversal safe⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  omega

theorem FourCliqueCondition.transfer {k : ℕ} (p : FourCliqueCondition G)
    (free : ∀ H : SimpleGraph V, H ≤ G → H.CliqueFree 4 → HasFree H k) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - k ∧ Transversal G T :=
  p.reduce.transfer free

end Erdos151

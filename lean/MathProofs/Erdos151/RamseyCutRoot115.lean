import MathProofs.Erdos151.RamseyRoots114

/-! An internal edge of a 25/69 cut can be deleted to invoke the
25/68 catalogue unless the edge is alone on some nine vertices.
The nine vertices are taken in the full graph. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Roots115
open Envelope113 Roots114 Parity104

variable {G : SimpleGraph P} {a b v : P} {S : Finset P}
variable {lo hi : ℕ} {X : P → Finset P}

def strike (G : SimpleGraph P) (a b : P) : SimpleGraph P where
  Adj x y := G.Adj x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
  symm := ⟨fun _ _ e => ⟨e.1.symm,fun t => e.2
    (t.elim (fun p => .inr p.symm) (fun p => .inl p.symm))⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

theorem drop_mass (edge : G.Adj a b) (i : a ∈ S) (j : b ∈ S) :
    mass (strike G a b) S + 2 = mass G S := by
  have ne := edge.ne
  have line (x) (_ : x ∈ S) :
      (neighborsIn (strike G a b) S x).card + (if x = a then 1 else 0) +
        (if x = b then 1 else 0) = (neighborsIn G S x).card := by
    by_cases p : x = a
    · subst x
      have eq : neighborsIn (strike G a b) S a = (neighborsIn G S a).erase b := by
        ext y
        simp only [mem_neighbors,mem_erase,strike,ne]
        tauto
      have t := mem_neighbors.mpr ⟨j,edge⟩
      rw [eq,card_erase_of_mem t,ite_eq_left rfl,ite_eq_right ne]
      have := card_pos.mpr ⟨b,t⟩
      omega
    by_cases q : x = b
    · subst x
      have eq : neighborsIn (strike G a b) S b = (neighborsIn G S b).erase a := by
        ext y
        simp only [mem_neighbors,mem_erase,strike,ne.symm]
        tauto
      have t := mem_neighbors.mpr ⟨i,edge.symm⟩
      rw [eq,card_erase_of_mem t,ite_eq_right ne.symm,ite_eq_left rfl]
      have := card_pos.mpr ⟨a,t⟩
      omega
    have eq : neighborsIn (strike G a b) S x = neighborsIn G S x := by
      ext y
      simp [mem_neighbors,strike,p,q]
    rw [eq,ite_eq_right p,ite_eq_right q,add_zero,add_zero]
  have all := sum_congr (s₁ := S) rfl line
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left i,ite_eq_left j,
    add_assoc] at all
  exact all

private theorem transfer (r : ResidualGraph lo hi X) {B : SimpleGraph P}
    (h : Thin B univ 8) (sub : B ≤ r.graph) (top : mass B univ ≤ 262)
    (inside : ∃ p : P ≃ P, ∀ x y, B.Adj (p x) (p y) → joins x y = true) :
    Contains34 X := by
  let Y := neighborsIn B univ
  have rr : ResidualGraph 0 131 Y := by
    refine ⟨fun _ e => (mem_neighbors.mp e).2.ne rfl,?_,Nat.zero_le _,top,?_⟩
    · intro x y e
      have f := (mem_neighbors.mp e).2
      refine ⟨mem_neighbors.mpr ⟨mem_univ _,f.symm⟩,disjoint_left.mpr ?_⟩
      intro z i j
      exact h.tf (mem_univ x) (mem_univ y) (mem_univ z) f
        (mem_neighbors.mp i).2 (mem_neighbors.mp j).2
    intro I ind
    exact h.cap I (subset_univ _) (fun _ _ i j e =>
      disjoint_left.mp (ind _ i) j (mem_neighbors.mpr ⟨mem_univ _,e⟩))
  obtain ⟨p,t⟩ := inside
  obtain ⟨q,m⟩ := copy rr ⟨p,fun x y e => t x y (mem_neighbors.mp e).2⟩
  exact ⟨q,fun x y e => sub (mem_neighbors.mp (m x y e)).2⟩

def Essential (G : SimpleGraph P) (v : P) : Prop :=
  ∀ a ∈ dual G univ v, ∀ b ∈ dual G univ v, G.Adj a b →
    ∃ I : Finset P, I.card = 9 ∧ Independent (strike G a b) I

theorem essential (test : Expanded) (r : ResidualGraph lo hi X) (h : Thin r.graph univ 8)
    (low : 260 ≤ mass r.graph univ) (high : mass r.graph univ ≤ 264)
    (out : ¬ Contains34 X) (root : v ∈ roots r.graph) : Essential r.graph v := by
  obtain ⟨d,m⟩ := (mem_filter.mp root).2
  intro a i b j e
  by_contra no
  let B := strike r.graph a b
  have sub : B ≤ r.graph := fun {_ _} z => z.1
  have thin : Thin B univ 8 := by
    refine ⟨fun _ _ _ k l n p q s => h.tf k l n (sub p) (sub q) (sub s),?_⟩
    intro I _ ind
    by_contra! too
    obtain ⟨J,k,n⟩ := exists_subset_card_eq (show 9 ≤ I.card from too)
    exact no ⟨J,n,ind.subset k⟩
  have budget : mass B univ + 2 = mass r.graph univ :=
    drop_mass e (mem_univ _) (mem_univ _)
  have sum : mass B (dual r.graph univ v) + 2 = mass r.graph (dual r.graph univ v) :=
    drop_mass e i j
  have same : neighborsIn B univ v = neighborsIn r.graph univ v := by
    ext x
    simp [mem_neighbors,B,strike,(mem_dual.mp i).2.1.symm,(mem_dual.mp j).2.1.symm]
  have eq : dual B univ v = dual r.graph univ v := by rw [dual,same]; rfl
  apply out
  apply transfer r thin sub (by omega)
  exact extend test thin (by omega) (by omega) (v := v)
    (by rw [same]; exact d) (.inr (by rw [eq]; omega))

end Erdos151.Roots115

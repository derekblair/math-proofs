import MathProofs.TomarPencil.AlignedTriplet

/-! A triplet forces the three columns away from the common triple to
split into nine Latin squares of order three. The three diagonal squares
extend to the specified subarrays. The six others use all different
labels. This restriction precedes any use of the proposed spreads. -/
namespace TomarPencil.TD
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L]
  {T : TD P L} {E U V W X I J H : Finset P} {D : Finset (Finset P)}

structure Pieces (T : TD P L) (E U : Finset P) (D : Finset (Finset P)) : Prop where
  common : U ∈ T.columns
  ne : U ≠ E
  card : D.card = 3
  small : ∀ Y ∈ D, Nonempty (T.Subarray E Y)
  parts : ∀ Y ∈ D, ∀ Z ∈ D, Y ≠ Z → U ∩ Y = U ∩ Z ∧
    ∀ V ∈ T.columns, V ≠ E → V ≠ U → Disjoint (V ∩ Y) (V ∩ Z)

def Side (T : TD P L) (E U V : Finset P) := V ∈ T.columns ∧ V ≠ E ∧ V ≠ U

def Balanced (I J H : Finset P) :=
  I = J ∧ J = H ∨ I ≠ J ∧ I ≠ H ∧ J ≠ H

/-- Every pair of symbols in the two indicated parts forces the third
part, and determines a unique row there. All ordered choices of sides
are required, so the same statement also applies to the other two pairs. -/
def Squares (T : TD P L) (E U : Finset P) (D : Finset (Finset P)) : Prop :=
  ∀ V W X, T.Side E U V → T.Side E U W → T.Side E U X → V ≠ W → V ≠ X → W ≠ X →
    ∀ I ∈ D, ∀ J ∈ D, ∀ H ∈ D, Balanced I J H →
      ∀ x ∈ V ∩ I, ∀ y ∈ W ∩ J, ∃! l, l ∈ T.rows ∧ x ∈ T.symbols l ∧
        y ∈ T.symbols l ∧ T.symbols l ∩ X ⊆ H

namespace Pieces
variable (p : T.Pieces E U D)

include p in
omit [DecidableEq L] in
theorem covers (v : T.Side E U V) : D.biUnion (fun I => V ∩ I) = V := by
  have s : D.biUnion (fun I => V ∩ I) ⊆ V := biUnion_subset.mpr fun _ _ => inter_subset_left
  apply eq_of_subset_of_card_le s
  have n (I) (i : I ∈ D) := (p.small I i).some.three _ v.1 v.2.1
  rw [card_biUnion (fun I i J j ne => (p.parts _ i _ j ne).2 _ v.1 v.2.1 v.2.2),
    sum_congr rfl n,sum_const,p.card,T.nine _ v.1]
  decide

omit [DecidableEq L] in
theorem forces (a : T.Subarray E I) (v : T.Side E U V) (w : T.Side E U W)
    (s : T.Side E U X) (vw : V ≠ W) {x y l}
    (hx : x ∈ V ∩ I) (hy : y ∈ W ∩ I)
    (h : l ∈ T.rows) (b : x ∈ T.symbols l) (c : y ∈ T.symbols l) :
    T.symbols l ∩ X ⊆ I := by
  obtain ⟨m,⟨hm,k,g⟩,_⟩ := a.pairs _ v.1 v.2.1 _ w.1 w.2.1 vw _ hx _ hy
  have e := (T.orthogonal _ v.1 _ w.1 vw _ (mem_inter.mp hx).1 _
    (mem_inter.mp hy).1).unique ⟨h,b,c⟩ ⟨a.sub hm,k,g⟩
  rw [e]
  exact a.restrict _ hm _ s.1 s.2.1

include p in
omit [DecidableEq L] in
theorem squares : T.Squares E U D := by
  intro V W X v w s vw vx wx I i J j H a r x hx y hy
  obtain ⟨l,⟨h,b,c⟩,t⟩ := T.orthogonal _ v.1 _ w.1 vw _ (mem_inter.mp hx).1 _
    (mem_inter.mp hy).1
  refine ⟨l,⟨h,b,c,?_⟩,fun m q => t m ⟨q.1,q.2.1,q.2.2.1⟩⟩
  rcases r with ⟨rfl,rfl⟩|⟨ij,ik,jk⟩
  · exact forces (p.small _ i).some v w s vw hx hy h b c
  intro z hz
  obtain ⟨g,d⟩ := mem_inter.mp hz
  obtain ⟨R,u,k⟩ := mem_biUnion.mp (show z ∈ D.biUnion (fun I => X ∩ I) by
    rw [p.covers s]; exact d)
  have card := p.card
  have eq : D = {I,J,H} :=
    (eq_of_subset_of_card_le (insert_subset i (insert_subset j (singleton_subset_iff.mpr a)))
      (by rw [card]; simp [ij,ik,jk])).symm
  rw [eq,mem_insert,mem_insert,mem_singleton] at u
  rcases u with rfl|rfl|rfl
  · have y' := forces (p.small _ i).some v s w vx hx k h b g (mem_inter.mpr ⟨c,(mem_inter.mp hy).1⟩)
    exact (disjoint_left.mp ((p.parts _ i _ j ij).2 _ w.1 w.2.1 w.2.2)
      (mem_inter.mpr ⟨(mem_inter.mp hy).1,y'⟩) hy).elim
  · have x' := forces (p.small _ j).some w s v wx hy k h c g (mem_inter.mpr ⟨b,(mem_inter.mp hx).1⟩)
    exact (disjoint_left.mp ((p.parts _ i _ j ij).2 _ v.1 v.2.1 v.2.2) hx
      (mem_inter.mpr ⟨(mem_inter.mp hx).1,x'⟩)).elim
  exact (mem_inter.mp k).2

end Pieces
end TomarPencil.TD

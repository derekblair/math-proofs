import MathProofs.Erdos151.RamseyFullSideLayout
import MathProofs.Erdos151.RamseyFullSideCheck

/-! Delete the second blank and its neighbors. The first blank keeps
its partner, if any, and every private neighbor missed by the second.
In the remaining graph its degree is at most four. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FullSide

variable {A : SimpleGraph Point} {D P Q R : Finset Point} {F : Frame A D}
  {g h k : List ℕ}

private def kept (A : SimpleGraph Point) (x y : Point) (U : Finset Point) :=
  U.filter fun z => A.Adj x z ∧ ¬ A.Adj y z

private theorem add_kept {U V : Finset Point} (x y : Point) (dis : Disjoint U V) :
    (kept A x y (U ∪ V)).card = (kept A x y U).card + (kept A x y V).card := by
  have cut : Disjoint (kept A x y U) (kept A x y V) :=
    (dis.mono_left (filter_subset _ _)).mono_right (filter_subset _ _)
  unfold kept at cut ⊢
  rw [filter_union,card_union_of_disjoint cut]

private theorem blank_kept (F : Frame A D) {p : Index × Index} (i : p ∈ apart) :
    base p.1 ≤ (kept A (F.f p.1) (F.f p.2) D).card := by
  obtain ⟨ne,_,size⟩ := pair_data.1 p i
  have unique : ∀ a b c : Fin 5, paired a c → paired b c → a = b := by decide +kernel
  let B := univ.filter fun j => paired p.1 j
  have sub : B.image F.f ⊆ kept A (F.f p.1) (F.f p.2) D := by
    intro z j
    obtain ⟨v,m,rfl⟩ := mem_image.mp j
    have e := (mem_filter.mp m).2
    exact mem_filter.mpr ⟨F.mem v,(F.edge _ _).mpr e,
      fun a => ne (unique _ _ _ e ((F.edge _ _).mp a))⟩
  have bound := card_le_card sub
  rw [card_image_of_injective _ F.inj] at bound
  exact size.le.trans bound

private theorem after_deletion {U : Finset Point} (cap : Thin A U 5)
    {x y : Point} (i : x ∈ U) (j : y ∈ U) (ne : x ≠ y) (miss : ¬ A.Adj x y) :
    (kept A x y U).card ≤ 4 := by
  have first : x ∈ dual A U y := mem_dual.mpr ⟨i,ne,fun e => miss e.symm⟩
  have sub : kept A x y U ⊆ neighborsIn A (dual A U y) x := by
    intro z m
    obtain ⟨d,e,no⟩ := mem_filter.mp m
    exact mem_neighbors.mpr ⟨mem_dual.mpr ⟨d,fun eq => miss (eq ▸ e),no⟩,e⟩
  exact (card_le_card sub).trans ((cap.away j).deg first)

private theorem private_kept (l : Layout F P g) (p : Index × Index) :
    bill g (remains p) = (kept A (F.f p.1) (F.f p.2) P).card := by
  have and_not : ∀ u v : Bool, (u && !v) = true ↔ u = true ∧ ¬ v = true := by decide
  have each (z) (i : z ∈ P) : remains p (l.code z) =
      if A.Adj (F.f p.1) z ∧ ¬ A.Adj (F.f p.2) z then 1 else 0 := by
    have a := l.adj z i p.1
    have b := l.adj z i p.2
    simp only [bits,mem_filter,mem_univ,true_and] at a b
    simp only [remains,and_not,a,b]
  rw [kept,l.total,sum_congr rfl each,← card_filter]

theorem no_deletion (l : Layout F P g) (m : Layout F Q h) (n : Layout F R k)
    (cap : Thin A (D ∪ P ∪ Q ∪ R) 5)
    (dp : Disjoint D P) (dq : Disjoint D Q) (dr : Disjoint D R)
    (pq : Disjoint P Q) (pr : Disjoint P R) (qr : Disjoint Q R)
    (test : tooMany g h k = true) : False := by
  obtain ⟨p,i,pass⟩ := List.any_eq_true.mp test
  have big := of_decide_eq_true pass
  obtain ⟨ne,no,_⟩ := pair_data.1 p i
  have mem (j) : F.f j ∈ D ∪ P ∪ Q ∪ R :=
    mem_union_left _ (mem_union_left _ (mem_union_left _ (F.mem j)))
  have bound := after_deletion cap (mem p.1) (mem p.2) (F.inj.ne ne)
    (fun e => no ((F.edge _ _).mp e))
  have a : Disjoint (D ∪ P ∪ Q) R :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨dr,pr⟩,qr⟩
  have b : Disjoint (D ∪ P) Q := disjoint_union_left.mpr ⟨dq,pq⟩
  rw [add_kept _ _ a,add_kept _ _ b,add_kept _ _ dp] at bound
  rw [private_kept l,private_kept m,private_kept n] at big
  have := blank_kept F i
  omega

end Erdos151.MarkSums.FullSide

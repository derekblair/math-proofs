import MathProofs.TomarPencil.Footprints
import MathProofs.TomarPencil.Charts

/-! Each of the three packets has a layout on the short lists. The
unresolved labelling step associates the same nine zeros to all three
layouts, respecting their groups, the edge partition and the color tests. -/
namespace TomarPencil
open Finset Tiles
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L}

namespace Board

def Placed (B : Board P L) (p : Fin 3) (t : List ℕ) : Prop :=
  ∃ x ∈ B.low p, ∃ V : B.View p x, ∃ f : P → ℕ, f x = 273 ∧
    Set.InjOn f (B.multiple p) ∧ t.toFinset = (B.multiple p).image f ∧
    ∀ u ∈ B.multiple p, V.Prints u (f u)

theorem Sieved.placement (h : B.Sieved) (p : Fin 3) :
    ∃ t ∈ layouts (B.low p).card, B.Placed p t := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (B.low p).card by
    rw [h.equal_extremes]; exact h.high_pos p)
  obtain ⟨V⟩ := h.view (mem_filter.mp hx).1 (mem_filter.mp hx).2
  obtain ⟨f,f0,d,r,k⟩ := V.number h hx
  have inj : Set.InjOn f (B.multiple p) := by
    intro u hu v hv eq
    exact V.unique h hu (k u hu) (k v hv) (by rw [eq,Nat.and_self])
  have a : ((B.low p).image f).card = (B.low p).card :=
    card_image_of_injOn (fun _ u _ v => inj (mem_union_left _ u) (mem_union_left _ v))
  have b : ((B.middle p).image f).card = 9-2*(B.low p).card := by
    rw [← h.middle_card]
    exact card_image_of_injOn (fun _ u _ v => inj (mem_union_right _ u) (mem_union_right _ v))
  have z : (B.low p).image f ∪ (B.middle p).image f = (B.multiple p).image f :=
    (image_union _ _).symm
  have free : ∀ u ∈ (B.middle p).image f, ∀ v ∈ (B.low p).image f, u &&& v ≠ u := by
    intro u hu v hv e
    obtain ⟨i,q,rfl⟩ := mem_image.mp hu
    obtain ⟨j,w,rfl⟩ := mem_image.mp hv
    have ij := V.unique h (mem_union_right _ q) (k _ (mem_union_right _ q))
      (k _ (mem_union_left _ w)) e
    subst j
    exact Nat.zero_ne_one ((mem_filter.mp w).2.symm.trans (mem_filter.mp q).2)
  have bound (i : Cell) :
      (((B.low p).image f ∪ (B.middle p).image f).filter fun u => u.testBit i.val).card ≤ 2 := by
    rw [z]
    have sub : (((B.multiple p).image f).filter fun u => u.testBit i.val) ⊆
        (B.ends (V.cell i)).image f := by
      intro u hu
      obtain ⟨v,w⟩ := mem_filter.mp hu
      obtain ⟨j,q,rfl⟩ := mem_image.mp v
      exact mem_image_of_mem _ ((k _ q i).mp w)
    exact (card_le_card sub).trans (card_image_le.trans (h.valid.edge _ _ (V.mem _)).1.le)
  obtain ⟨t,s,e⟩ := layouts_mem (f0 ▸ mem_image_of_mem f hx : 273 ∈ (B.low p).image f)
    a b (by rintro u hu; obtain ⟨i,q,rfl⟩ := mem_image.mp hu; exact d i q)
    (by rintro u hu; obtain ⟨i,q,rfl⟩ := mem_image.mp hu; exact r i q) free bound
  exact ⟨t,s,x,hx,V,f,f0,inj,e.trans z,k⟩

def Drawn (B : Board P L) : Prop :=
  ∀ p, ∃ n ∈ ([1,2,3] : List ℕ), ∃ t ∈ layouts n, B.Placed p t

theorem Sieved.drawn (h : B.Sieved) : B.Drawn := by
  intro p
  refine ⟨(B.low p).card,?_,h.placement p⟩
  rw [h.equal_extremes]
  have a := h.high_le p
  have b := h.high_pos p
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

end Board

def LabelCensus (P L : Type*) [DecidableEq P] [DecidableEq L] (cs : Book) : Prop :=
  ∀ t ∈ remaining, ∀ B : Board P L, B.Sieved → B.HasType t → B.Drawn →
    ∃ c ∈ cs, ∃ key dirs, B.FitsAll key c.1 dirs

theorem rows_of_labels {cs : Book} (h : LabelCensus P L cs) : RowCensus P L cs :=
  fun t ht B s k => h t ht B s k s.drawn

end TomarPencil

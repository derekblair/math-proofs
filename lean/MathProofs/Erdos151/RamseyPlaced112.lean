import MathProofs.Erdos151.RamseyRestore112

/-! Keep the marked deletion as a subset of the actual 33-vertex graph. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Placed112
open Frozen LinkedRows110
open LinkedGraph110 (Point graph)

abbrev W := Point ⊕ Option Mark
local notation "pt" => @Sum.inl Point (Option Mark)
local notation "tag" => (fun a : Mark => @Sum.inr Point (Option Mark) (some a))

structure Placement (G : SimpleGraph W) (T M : Finset W) : Prop where
  sub : M ⊆ T
  four : M.card = 4
  independent : Independent G M
  blanks : ((T \ M).filter fun x => neighborsIn G M x = ∅).card = 2
  privateCount : ∀ a ∈ M, ((T \ M).filter fun x => neighborsIn G M x = {a}).card = 4
  small : ∀ x ∈ T \ M, (neighborsIn G M x).card ≤ 2
  unique : ∀ x ∈ T \ M, (neighborsIn G M x).card = 2 →
    ∀ y ∈ T \ M, neighborsIn G M x = neighborsIn G M y → x = y

/-- One graph of order 33, a root and a placement in its deletion.
No hypothesis about the original 34 points or their six labels. -/
def Exclude (n e : ℕ) : Prop :=
  ∀ {G : SimpleGraph W} {S M : Finset W} {v : W}, Thin G S 8 → S.card = 33 → v ∈ S →
    Placement G (dual G S v) M → (dual G S v).card = n → mass G (dual G S v) = 2*e → False

def Tests : Prop := Exclude 25 66 ∧ Exclude 26 75 ∧ Exclude 26 76

variable {X : Point → Finset Point} {L : Point → Finset Mark}
  {K : Finset Mark} {a b : Mark}

theorem placed (r : ResidualGraph 118 134 X) (h : Double106.Layout r.graph L)
    (t : (blank L).card = 2) (small : ∀ x, (L x).card ≤ 2) (m : K.card = 4) :
    Placement (rebuild r L) (lifted L K) (K.image tag) := by
  have outside : lifted L K \ K.image tag = (Frozen.inside L K).image pt := by
    rw [lifted,union_sdiff_cancel_right (pt_mark_disjoint _ _)]
  have copies {B : Finset Mark} (i : B ⊆ K) :
      (((lifted L K \ K.image tag).filter fun x =>
        neighborsIn (rebuild r L) (K.image tag) x = B.image tag)).card =
          (univ.filter fun x => L x = B).card := by
    rw [outside,filter_image,card_image_of_injective _ Sum.inl_injective]
    apply congrArg card
    ext x
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,e⟩
      rw [Restore112.marked r j] at e
      exact image_injective mark_injective e
    intro e
    have j := Frozen.mem_inside.mpr (show L x ⊆ K from e.symm ▸ i)
    exact ⟨j,by rw [Restore112.marked r j,e]⟩
  refine ⟨subset_union_right,by rw [card_image_of_injective _ mark_injective,m],?_,?_,?_,?_,?_⟩
  · intro x y i j
    obtain ⟨u,_,rfl⟩ := mem_image.mp i
    obtain ⟨v,_,rfl⟩ := mem_image.mp j
    exact id
  · have c := copies (empty_subset K)
    rw [image_empty] at c
    rw [c]
    simpa only [blank,card_eq_zero] using t
  · intro x i
    obtain ⟨u,j,rfl⟩ := mem_image.mp i
    have c := copies (singleton_subset_iff.mpr j)
    rw [image_singleton] at c
    exact c.trans (h.full u)
  · rw [outside]
    intro x i
    obtain ⟨u,j,rfl⟩ := mem_image.mp i
    rw [Restore112.marked r j,card_image_of_injective _ mark_injective]
    exact small u
  rw [outside]
  intro x i two y j eq
  obtain ⟨u,p,rfl⟩ := mem_image.mp i
  obtain ⟨v,q,rfl⟩ := mem_image.mp j
  rw [Restore112.marked r p,card_image_of_injective _ mark_injective] at two
  rw [Restore112.marked r p,Restore112.marked r q] at eq
  exact congrArg pt (h.unique (mem_filter.mpr ⟨mem_univ _,two⟩)
    (image_injective mark_injective eq))

theorem remove (r : ResidualGraph 118 134 X) (L : Point → Finset Mark)
    (a b : Mark) : dual (rebuild r L) (lifted L (univ.erase a)) (tag b) =
      lifted L (univ \ {b,a}) := by
  ext w
  rcases w with x|(_|c)
  · simp only [mem_dual,mem_lifted_pt,
      rebuild,edges,Frozen.mem_inside]
    constructor
    · rintro ⟨s,_,no⟩ y i
      exact mem_sdiff.mpr ⟨mem_univ _,by
        rw [mem_insert,mem_singleton]
        exact not_or.mpr ⟨fun e => no (e ▸ i),(mem_erase.mp (s i)).1⟩⟩
    intro s
    have miss (y) (i : y ∈ L x) : y ≠ b ∧ y ≠ a := by
      simpa using (mem_sdiff.mp (s i)).2
    exact ⟨fun y i => mem_erase.mpr ⟨(miss y i).2,mem_univ _⟩,
      Sum.inl_ne_inr,fun i => (miss b i).1 rfl⟩
  · simp [mem_dual,root_not_lifted]
  simp [mem_dual,mem_lifted_mark,rebuild,edges,and_comm]

theorem use_test (r : ResidualGraph 118 134 X)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (h : Double106.Layout r.graph L) (t : (blank L).card = 2)
    (small : ∀ x, (L x).card ≤ 2) (g : Good (graph L) a) (ne : b ≠ a)
    {n e : ℕ} (test : Exclude n e) :
    let T := Frozen.inside L (univ \ {b,a})
    T.card + 4 = n → mass r.graph T + 2*(∑ x ∈ T, (L x).card) ≠ 2*e := by
  intro T order bad
  have row6 : (row L a).card = 6 := by rw [LinkedGraph110.length h small,g.1]
  have complement : Frozen.inside L (univ.erase a) = univ \ row L a := by
    ext x
    simp only [Frozen.mem_inside,mem_sdiff,mem_univ,true_and]
    simp only [row,mem_filter,mem_univ,true_and]
    exact ⟨fun s i => (mem_erase.mp (s i)).1 rfl,fun no _ i =>
      mem_erase.mpr ⟨fun e => no (e ▸ i),mem_univ _⟩⟩
  have five : (univ.erase a).card = 5 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have four : (univ \ ({b,a} : Finset Mark)).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_pair_eq_two_iff.mpr ne]
  have cap := rebuild_thin_inside ok r (univ.erase a)
  rw [five] at cap
  have size : (lifted L (univ.erase a)).card = 33 := by
    rw [lifted,card_union_of_disjoint (pt_mark_disjoint _ _),
      card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ mark_injective,
      complement,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,row6,five]
  have root : tag b ∈ lifted L (univ.erase a) :=
    (mem_lifted_mark b).mpr (mem_erase.mpr ⟨ne,mem_univ _⟩)
  apply test cap size root (M := (univ \ ({b,a} : Finset Mark)).image tag)
  · rw [remove]
    exact placed r h t small four
  · rw [remove,lifted,card_union_of_disjoint (pt_mark_disjoint _ _),
      card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ mark_injective,four]
    exact order
  rw [remove,rebuild_mass_inside]
  exact bad

end Erdos151.Placed112

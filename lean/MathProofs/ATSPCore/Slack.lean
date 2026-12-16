import MathProofs.ATSPCore.Dual

/-! The smallest slack on the boundary gives a nonnegative dual
adjustment. An empty boundary certifies a Hall obstruction. -/
noncomputable section
namespace ATSPCore.Hungarian
open Finset
open scoped Classical
variable {V : Type}

def boundary (w : Table V) (U : Finset V) (t : Tree V) :=
  (t.X ×ˢ (U \ t.Y)).filter fun p => w p.1 p.2 ≠ none

def slack (w : Table V) (t : Tree V) (p : V × V) :=
  cost w p.1 p.2 - (t.d.p p.1 + t.d.q p.2)

def pick (w : Table V) (U : Finset V) (t : Tree V) : Option (V × V) :=
  if h : (boundary w U t).Nonempty then
    some (exists_min_image _ (slack w t) h).choose
  else none

def raiseDual (t : Tree V) (δ : ℤ) : Tree V :=
  { t with d := ⟨fun x => if x ∈ t.X then t.d.p x + δ else t.d.p x,
                  fun y => if y ∈ t.Y then t.d.q y - δ else t.d.q y⟩ }

variable {R U D L : Finset V} {t : Tree V} {w : Table V} {x y : V}

lemma on_boundary : (x,y) ∈ boundary w U t ↔ x ∈ t.X ∧ y ∈ U ∧ y ∉ t.Y ∧ w x y ≠ none := by
  simp only [boundary,mem_filter,mem_product,mem_sdiff]
  tauto

lemma stuck (inv : Inv w R U D L t) (sub : D ⊆ R) (hp : pick w U t = none) :
    ¬ Has w R U := by
  unfold pick at hp
  split at hp
  · contradiction
  next no =>
    rintro ⟨f,b,h⟩
    have inc : t.X.image f ⊆ t.Y := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have hr := sub (inv.rows hx)
      by_contra bad
      exact no ⟨(x,f x),on_boundary.mpr ⟨hx,b.into _ hr,bad,h x hr⟩⟩
    have le := card_le_card inc
    have inj : Set.InjOn f t.X := fun _ hx _ hy => b.inj _ (sub (inv.rows hx)) _ (sub (inv.rows hy))
    rw [card_image_of_injOn inj,inv.size] at le
    omega

lemma pick_spec (hp : pick w U t = some (x,y)) :
    (x,y) ∈ boundary w U t ∧ ∀ e ∈ boundary w U t, slack w t (x,y) ≤ slack w t e := by
  unfold pick at hp
  split at hp
  next h =>
    rw [← Option.some.inj hp]
    exact (exists_min_image _ (slack w t) h).choose_spec
  contradiction

theorem raise_min (inv : Inv w R U D L t) (sub : D ⊆ R)
    (hb : (x,y) ∈ boundary w U t)
    (least : ∀ e ∈ boundary w U t, slack w t (x,y) ≤ slack w t e) :
    let u := raiseDual t (slack w t (x,y))
    Inv w R U D L u ∧ x ∈ u.X ∧ y ∈ U ∧ y ∉ u.Y ∧ w x y ≠ none ∧
      u.d.p x + u.d.q y = cost w x y := by
  obtain ⟨hx,hy,hn,he⟩ := on_boundary.mp hb
  let δ := slack w t (x,y)
  have pos : 0 ≤ δ := sub_nonneg.mpr (inv.dual _ (sub (inv.rows hx)) _ hy he)
  refine ⟨⟨inv.rows,inv.cols,inv.size,?_,?_,inv.tree,inv.agree⟩,hx,hy,hn,he,?_⟩
  · intro u hu v hv e
    have old := inv.dual u hu v hv e
    change (if u ∈ t.X then t.d.p u + δ else t.d.p u) +
      (if v ∈ t.Y then t.d.q v - δ else t.d.q v) ≤ _
    by_cases h : u ∈ t.X
    · by_cases k : v ∈ t.Y
      · rw [ite_eq_left h,ite_eq_left k]; omega
      have bound : δ ≤ cost w u v - (t.d.p u + t.d.q v) :=
        least (u,v) (on_boundary.mpr ⟨h,hv,k,e⟩)
      rw [ite_eq_left h,ite_eq_right k]
      omega
    rw [ite_eq_right h]
    split <;> omega
  · intro a ha
    have b := inv.tight a ha
    refine ⟨b.bij,b.live,?_⟩
    intro u hu
    simp only [raiseDual,inv.tree a ha u hu]
    have := b.hit _ hu
    split <;> omega
  simp only [raiseDual,slack,ite_eq_left hx,ite_eq_right hn]
  omega

theorem raise_inv (inv : Inv w R U D L t) (sub : D ⊆ R) (hp : pick w U t = some (x,y)) :
    let u := raiseDual t (slack w t (x,y))
    Inv w R U D L u ∧ x ∈ u.X ∧ y ∈ U ∧ y ∉ u.Y ∧ w x y ≠ none ∧
      u.d.p x + u.d.q y = cost w x y := by
  exact raise_min inv sub (pick_spec hp).1 (pick_spec hp).2

end ATSPCore.Hungarian

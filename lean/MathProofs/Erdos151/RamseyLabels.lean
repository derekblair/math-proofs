import MathProofs.Erdos151.RamseyCases

/-! Necessary label constraints in a saturated extension to 41 vertices.
The test works in any numbering of the residual graph. -/
open Finset
namespace Erdos151

variable {q d : ℕ} {E : Fin q → Fin q → Bool} {L : Fin q → Finset (Fin d)}

/-- The two entries require a common label. Equal entries just require
one label on that vertex. -/
def need (E : Fin q → Fin q → Bool) (x y : Fin q) : Bool :=
  decide (x = y ∨ (E x y = false ∧ ∀ z, E x z = false ∨ E y z = false))

/-- An independent eight-set can miss at most one root neighbor. -/
structure LabelRules (E : Fin q → Fin q → Bool) (L : Fin q → Finset (Fin d)) : Prop where
  apart : ∀ x y, E x y = true → Disjoint (L x) (L y)
  pair : ∀ x y, need E x y = true → ∃ a, a ∈ L x ∧ a ∈ L y
  hit : ∀ I : Finset (Fin q), I.card = 8 → (∀ x ∈ I, ∀ y ∈ I, E x y = false) →
    ∀ a b : Fin d, a ≠ b → ∃ x ∈ I, a ∈ L x ∨ b ∈ L x

def Represents (X : Fin q → Finset (Fin q)) (E : Fin q → Fin q → Bool)
    (p : Fin q ≃ Fin q) : Prop :=
  ∀ x y, E x y = true ↔ p y ∈ X (p x)

set_option synthInstance.maxSize 2048 in
theorem rules_of_layer {X : Fin q → Finset (Fin q)} {lo r a b : ℕ}
    (ok : layerTest 9 lo r a b X L = true)
    {p : Fin q ≃ Fin q} (copy : Represents X E p) : LabelRules E (fun x => L (p x)) := by
  unfold layerTest at ok
  rw [decide_eq_true_eq] at ok
  obtain ⟨degree,edges,cover,_,_,_,_,_,ind⟩ := ok
  refine ⟨fun x y e => (edges _ _ ((copy x y).mp e)).2.2,?_,?_⟩
  · intro x y gap
    unfold need at gap
    rw [decide_eq_true_eq] at gap
    rcases gap with rfl|⟨miss,sep⟩
    · obtain ⟨i,t⟩ := card_pos.mp (degree (p x)).2.1
      exact ⟨i,t,t⟩
    by_cases eq : x = y
    · subst y
      obtain ⟨i,t⟩ := card_pos.mp (degree (p x)).2.1
      exact ⟨i,t,t⟩
    have dis : Disjoint (X (p x)) (X (p y)) := by
      apply disjoint_left.mpr
      intro z u v
      obtain ⟨t,rfl⟩ := p.surjective z
      have s := (copy x t).mpr u
      have t' := (copy y t).mpr v
      rcases sep t with h|h
      · simp [h] at s
      · simp [h] at t'
    have out : p y ∉ X (p x) := fun w => by
      have := (copy x y).mpr w
      simp [miss] at this
    exact not_disjoint_iff.mp ((cover _ _ (p.injective.ne eq) out).resolve_left (not_not.mpr dis))
  · intro I n f i j ne
    have free : ∀ x ∈ I.image p, Disjoint (I.image p) (X x) := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      apply disjoint_left.mpr
      intro y hy e
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      have := (copy u v).mpr e
      simp [f u hu v hv] at this
    have count := (ind _ free).2
    rw [card_image_of_injective _ p.injective,n] at count
    let T := (I.image p).biUnion L
    have seen (c : Fin d) (m : c ∈ T) : ∃ x ∈ I, c ∈ L (p x) := by
      obtain ⟨u,r,h⟩ := mem_biUnion.mp m
      obtain ⟨x,t,rfl⟩ := mem_image.mp r
      exact ⟨x,t,h⟩
    by_contra bad
    have oi : i ∉ T := by
      intro m
      obtain ⟨x,t,h⟩ := seen i m
      exact bad ⟨x,t,.inl h⟩
    have oj : j ∉ T := by
      intro m
      obtain ⟨x,t,h⟩ := seen j m
      exact bad ⟨x,t,.inr h⟩
    have le := card_le_card (subset_univ (insert i (insert j T)))
    rw [card_insert_of_notMem (by simp [ne,oi]),card_insert_of_notMem oj,card_univ,
      Fintype.card_fin] at le
    unfold T at le
    omega

def conflicts (E : Fin q → Fin q → Bool) (A B : List (Fin q)) : Bool :=
  decide (∃ x ∈ A, ∃ y ∈ B, E x y = true)

theorem LabelRules.different (r : LabelRules E L) {A B : List (Fin q)}
    {a b : Fin d} (ha : ∀ x ∈ A, a ∈ L x) (hb : ∀ y ∈ B, b ∈ L y)
    (cross : conflicts E A B = true) : a ≠ b := by
  unfold conflicts at cross
  obtain ⟨x,u,y,v,e⟩ := of_decide_eq_true cross
  rintro rfl
  exact disjoint_left.mp (r.apart x y e) (ha x u) (hb y v)

/-- Start by naming all d labels using d mutually conflicting demands. -/
def basisCheck (E : Fin q → Fin q → Bool) (B : Fin d → Fin q × Fin q) : Bool :=
  decide ((∀ i, need E (B i).1 (B i).2 = true) ∧
    ∀ i j, i ≠ j → conflicts E [(B i).1,(B i).2] [(B j).1,(B j).2] = true)

def Carries (L : Fin q → Finset (Fin d)) (p : Fin d ≃ Fin d)
    (A : Fin d → List (Fin q)) : Prop :=
  ∀ i, ∀ x ∈ A i, p i ∈ L x

theorem LabelRules.basis (r : LabelRules E L) {B : Fin d → Fin q × Fin q}
    (ok : basisCheck E B = true) :
    ∃ p : Fin d ≃ Fin d, Carries L p (fun i => [(B i).1,(B i).2]) := by
  unfold basisCheck at ok
  obtain ⟨a,b⟩ := of_decide_eq_true ok
  choose f hf using fun i => r.pair _ _ (a i)
  have both (i) : ∀ x ∈ [(B i).1,(B i).2], f i ∈ L x := by
    intro x t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl
    · exact (hf i).1
    · exact (hf i).2
  have inj : Function.Injective f := by
    intro i j e
    exact Classical.byContradiction fun ne => r.different (both i) (both j) (b i j ne) e
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,both⟩

end Erdos151

import Mathproofs.MatrixExponent.LayeredSorting
import Mathproofs.MatrixExponent.IndexedLayer

noncomputable section
namespace Mathproofs.MatrixExponent.Batcher

def layerEnd (l : List Comparator) (i : Fin l.length) (b : Bool) : ℕ :=
  if b then (l.get i).right else (l.get i).left

def occupiedWire {m : ℕ} {l : List Comparator} (v : ValidLayer m l)
    (p : Fin l.length × Bool) : Fin m :=
  ⟨layerEnd l p.1 p.2, by
    have h := v.1 (l.get p.1) (List.get_mem _ _)
    rcases p with ⟨i,b⟩
    cases b
    · exact lt_trans h.1 h.2
    · exact h.2⟩

private theorem endpoint_ne_of_separate {l : List Comparator} {i j : Fin l.length}
    (h : Separate (l.get i) (l.get j)) (b d : Bool) :
    layerEnd l i b ≠ layerEnd l j d := by
  rcases h with ⟨h₀, h₁, h₂, h₃⟩
  cases b <;> cases d <;> simp_all [layerEnd]

theorem occupiedWire_injective {m : ℕ} {l : List Comparator} (v : ValidLayer m l) :
    Function.Injective (occupiedWire v) := by
  rintro ⟨i,b⟩ ⟨j,d⟩ he
  have hh : layerEnd l i b = layerEnd l j d := congrArg Fin.val he
  have sep := List.pairwise_iff_getElem.mp v.2
  have heq : i = j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · exact False.elim (endpoint_ne_of_separate (sep _ _ i.isLt j.isLt hij) b d hh)
    · exact hij
    · exact False.elim (endpoint_ne_of_separate (sep _ _ j.isLt i.isLt hji) d b hh.symm)
  subst j
  have hb := (v.1 (l.get i) (List.get_mem _ _)).1
  cases b <;> cases d <;> simp_all [layerEnd]

abbrev IdleWire {m : ℕ} {l : List Comparator} (v : ValidLayer m l) :=
  ↥((Set.range (occupiedWire v))ᶜ : Set (Fin m))

noncomputable local instance {m : ℕ} {l : List Comparator} (v : ValidLayer m l) :
    Fintype (IdleWire v) := Fintype.ofFinite _

def idleCount {m : ℕ} {l : List Comparator} (v : ValidLayer m l) : ℕ :=
  Fintype.card (IdleWire v)

def scheduledWords {m : ℕ} {l : List Comparator} (v : ValidLayer m l) :
    Network.LayerWord l.length (idleCount v) ≃ Fin m := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective (occupiedWire v) (occupiedWire_injective v))
      (Fintype.equivFin (IdleWire v)).symm).trans (Equiv.Set.sumCompl _)

@[simp] theorem scheduledWords_occupied {m : ℕ} {l : List Comparator} (v : ValidLayer m l)
    (p : Fin l.length × Bool) : scheduledWords v (.inl p) = occupiedWire v p := rfl

theorem scheduledWords_idle {m : ℕ} {l : List Comparator} (v : ValidLayer m l)
    (p : Fin (idleCount v)) : scheduledWords v (.inr p) ∉ Set.range (occupiedWire v) := by
  exact ((Fintype.equivFin (IdleWire v)).symm p).property

theorem execute_layer_idle {α : Type*} [LinearOrder α] (l : List Comparator)
    (x : ℕ → α) (i : ℕ)
    (hi : ∀ c ∈ l, i ≠ c.left ∧ i ≠ c.right) : execute l x i = x i := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih =>
    change execute l (c.run x) i = _
    rw [ih (c.run x) (fun d hd => hi d (List.mem_cons_of_mem c hd))]
    have hh := hi c (by simp)
    simp [Comparator.run, hh.1, hh.2]

theorem execute_layer_at {α : Type*} [LinearOrder α] {l : List Comparator}
    (h : l.Pairwise Separate) {c : Comparator} (hc : c ∈ l)
    (x : ℕ → α) (i : ℕ) (hi : i = c.left ∨ i = c.right) :
    execute l x i = c.run x i := by
  induction l generalizing x with
  | nil => simp at hc
  | cons d l ih =>
    obtain ⟨hd, ht⟩ := List.pairwise_cons.mp h
    change execute l (d.run x) i = _
    rcases List.mem_cons.mp hc with rfl | hm
    · apply execute_layer_idle
      intro e he
      obtain ⟨h₀,h₁,h₂,h₃⟩ := hd e he
      rcases hi with rfl | rfl
      · exact ⟨h₀,h₁⟩
      · exact ⟨h₂,h₃⟩
    · rw [ih ht hm]
      obtain ⟨h₀,h₁,h₂,h₃⟩ := hd c hm
      rcases hi with rfl | rfl <;>
        simp [Comparator.run, Ne.symm h₀, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]

def scheduledLayer {R : Type*} [CommSemiring R] {m : ℕ} {l : List Comparator}
    (v : ValidLayer m l) (n : ℕ) :
    Network R (Network.IndexedLayerPort m n) :=
  Network.indexedLayer (scheduledWords v) (fun p => !(l.get p).ascending)

theorem volume_scheduledLayer {R : Type*} [CommSemiring R]
    {m n : ℕ} {l : List Comparator} (v : ValidLayer m l) (hn : 1 ≤ n) :
    (scheduledLayer (R := R) v n).volume ≤ 31*m*n :=
  Network.volume_indexedLayer _ _ hn

theorem execute_scheduled_comparator {α : Type*} [LinearOrder α]
    {m : ℕ} {l : List Comparator} (v : ValidLayer m l) (x : ℕ → α)
    (p : Fin l.length) (b : Bool) :
    execute l x (scheduledWords v (.inl (p,b))).val =
      (l.get p).run x (layerEnd l p b) := by
  rw [scheduledWords_occupied]
  apply execute_layer_at v.2 (List.get_mem _ _)
  cases b <;> simp [occupiedWire, layerEnd]

theorem execute_scheduled_idle {α : Type*} [LinearOrder α]
    {m : ℕ} {l : List Comparator} (v : ValidLayer m l) (x : ℕ → α)
    (p : Fin (idleCount v)) :
    execute l x (scheduledWords v (.inr p)).val = x (scheduledWords v (.inr p)).val := by
  apply execute_layer_idle
  intro c hc
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
  subst c
  constructor
  · intro he
    apply scheduledWords_idle v p
    exact ⟨(i,false), Fin.ext he.symm⟩
  · intro he
    apply scheduledWords_idle v p
    exact ⟨(i,true), Fin.ext he.symm⟩

#print axioms execute_scheduled_comparator
#print axioms execute_scheduled_idle
#print axioms execute_layer_at
#print axioms execute_layer_idle
#print axioms volume_scheduledLayer
#print axioms occupiedWire_injective
#print axioms scheduledWords_occupied
#print axioms scheduledWords_idle

end Mathproofs.MatrixExponent.Batcher

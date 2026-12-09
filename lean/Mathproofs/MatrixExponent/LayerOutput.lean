import Mathproofs.MatrixExponent.ScheduledLayer

noncomputable section
namespace Mathproofs.MatrixExponent.Network

abbrev LayerBits (m n : ℕ) := Fin m → Fin n → Bool

def indexedComparisonInput {m n c f : ℕ} (words : LayerWord c f ≃ Fin m)
    (down : Fin c → Bool) (a : LayerBits m n) (p : Fin c) (b : Bool) (i : Fin n) : Bool :=
  a (words (.inl (p, orientLayerLane (down p) b))) i

def indexedComparisonSwap {m n c f : ℕ} (words : LayerWord c f ≃ Fin m)
    (down : Fin c → Bool) (a : LayerBits m n) (p : Fin c) : Bool :=
  decide (WordComparator.value n (indexedComparisonInput words down a p true) <
    WordComparator.value n (indexedComparisonInput words down a p false))

def indexedLayerOutput {m n c f : ℕ} (words : LayerWord c f ≃ Fin m)
    (down : Fin c → Bool) (a : LayerBits m n) : LayerBits m n :=
  fun j i =>
    match words.symm j with
    | .inl (p,b) =>
      indexedComparisonInput words down a p
        (xor (orientLayerLane (down p) b) (indexedComparisonSwap words down a p)) i
    | .inr _ => a j i

def layerBoundary {m n : ℕ} (a b : LayerBits m n) : IndexedLayerPort m n → Bool
  | (false,j,i) => a j i
  | (true,j,i) => b j i

theorem indexedLayerAccept_iff_output {m n c f : ℕ} (words : LayerWord c f ≃ Fin m)
    (down : Fin c → Bool) (a b : LayerBits m n) :
    indexedLayerAccept words down (layerBoundary a b) ↔
      b = indexedLayerOutput words down a := by
  have swap_eq (p : Fin c) :
      exchangeSelector n (fun x : ExchangePort n =>
        layerBoundary a b (x.1.1, words (.inl (p, orientLayerLane (down p) x.1.2)), x.2)) =
        indexedComparisonSwap words down a p := by
    rw [exchangeSelector_eq_lt]
    rfl
  have cmp (p : Fin c) (t : Bool) (i : Fin n) :
      indexedLayerOutput words down a (words (.inl (p, orientLayerLane (down p) t))) i =
        indexedComparisonInput words down a p
          (xor t (indexedComparisonSwap words down a p)) i := by
    simp only [indexedLayerOutput, Equiv.symm_apply_apply, orientLayerLane_involutive]
  have idle (p : Fin f) (i : Fin n) :
      indexedLayerOutput words down a (words (.inr p)) i = a (words (.inr p)) i := by
    simp only [indexedLayerOutput, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨hc,hf⟩
    funext j i
    obtain ⟨q,rfl⟩ := words.surjective j
    rcases q with ⟨p,t⟩ | p
    · have h := hc p i (orientLayerLane (down p) t)
      change b (words (.inl (p, orientLayerLane (down p) (orientLayerLane (down p) t)))) i =
        indexedComparisonInput words down a p
          (xor (orientLayerLane (down p) t)
            (exchangeSelector n (fun x : ExchangePort n =>
              layerBoundary a b (x.1.1, words (.inl (p, orientLayerLane (down p) x.1.2)), x.2)))) i at h
      rw [swap_eq, ← cmp, orientLayerLane_involutive] at h
      exact h
    · rw [idle]
      exact hf p i
  · intro eq
    constructor
    · intro p i t
      change b (words (.inl (p, orientLayerLane (down p) t))) i =
        indexedComparisonInput words down a p
          (xor t (exchangeSelector n (fun x : ExchangePort n =>
            layerBoundary a b (x.1.1, words (.inl (p, orientLayerLane (down p) x.1.2)), x.2)))) i
      rw [swap_eq, eq, cmp]
    · intro p i
      change b (words (.inr p)) i = a (words (.inr p)) i
      rw [eq, idle]

open Classical in
theorem eval_indexedLayer_boundary {R : Type*} [CommSemiring R] {m n c f : ℕ}
    (words : LayerWord c f ≃ Fin m) (down : Fin c → Bool) (a b : LayerBits m n) :
    (indexedLayer (R := R) words down).eval (layerBoundary a b) =
      if b = indexedLayerOutput words down a then 1 else 0 := by
  classical
  rw [eval_indexedLayer]
  have h := indexedLayerAccept_iff_output words down a b
  by_cases he : b = indexedLayerOutput words down a
  · rw [ite_eq_left (h.mpr he), ite_eq_left he]
  · rw [ite_eq_right (he ∘ h.mp), ite_eq_right he]

#print axioms indexedLayerAccept_iff_output
#print axioms eval_indexedLayer_boundary
end Mathproofs.MatrixExponent.Network

namespace Mathproofs.MatrixExponent.Batcher
open Network

def scheduledOutput {m n : ℕ} {l : List Comparator} (v : ValidLayer m l)
    (a : LayerBits m n) : LayerBits m n :=
  indexedLayerOutput (scheduledWords v) (fun p => !(l.get p).ascending) a

open Classical in
theorem eval_scheduledLayer_boundary {R : Type*} [CommSemiring R]
    {m n : ℕ} {l : List Comparator} (v : ValidLayer m l) (a b : LayerBits m n) :
    (scheduledLayer (R := R) v n).eval (layerBoundary a b) =
      if b = scheduledOutput v a then 1 else 0 := by
  classical
  rw [scheduledLayer, eval_indexedLayer_boundary]
  by_cases h : b = scheduledOutput v a
  · have hh : b = indexedLayerOutput (scheduledWords v) (fun p => !(l.get p).ascending) a := h
    rw [ite_eq_left hh, ite_eq_left h]
  · have hh : b ≠ indexedLayerOutput (scheduledWords v) (fun p => !(l.get p).ascending) a := h
    rw [ite_eq_right hh, ite_eq_right h]

def layerValue {m n : ℕ} (a : LayerBits m n) (i : ℕ) : ℕ :=
  if h : i < m then WordComparator.value n (a ⟨i,h⟩) else 0

@[simp] theorem layerValue_wire {m n : ℕ} (a : LayerBits m n) (i : Fin m) :
    layerValue a i.val = WordComparator.value n (a i) := by
  simp [layerValue, i.isLt]

theorem scheduledOutput_values {m n : ℕ} {l : List Comparator}
    (v : ValidLayer m l) (a : LayerBits m n) (j : Fin m) :
    WordComparator.value n (scheduledOutput v a j) = execute l (layerValue a) j.val := by
  let w := scheduledWords v
  let down := fun p : Fin l.length => !(l.get p).ascending
  have ha : indexedLayerAccept w down (layerBoundary a (scheduledOutput v a)) :=
    (indexedLayerAccept_iff_output w down a _).2 rfl
  obtain ⟨q,rfl⟩ := w.surjective j
  rcases q with ⟨p,t⟩ | p
  · let c := l.get p
    have h := exchangeAccept_min_max n _ (ha.1 p)
    change WordComparator.value n (scheduledOutput v a (w (.inl (p, orientLayerLane (!c.ascending) false)))) =
      min (WordComparator.value n (a (w (.inl (p, orientLayerLane (!c.ascending) false)))))
        (WordComparator.value n (a (w (.inl (p, orientLayerLane (!c.ascending) true))))) ∧
      WordComparator.value n (scheduledOutput v a (w (.inl (p, orientLayerLane (!c.ascending) true)))) =
      max (WordComparator.value n (a (w (.inl (p, orientLayerLane (!c.ascending) false)))))
        (WordComparator.value n (a (w (.inl (p, orientLayerLane (!c.ascending) true))))) at h
    have hb : c.left < c.right := (v.1 (l.get p) (List.get_mem _ _)).1
    have hn : c.right ≠ c.left := hb.ne'
    have hl : layerValue a c.left = WordComparator.value n (a (w (.inl (p,false)))) :=
      layerValue_wire a (occupiedWire v (p,false))
    have hr : layerValue a c.right = WordComparator.value n (a (w (.inl (p,true)))) :=
      layerValue_wire a (occupiedWire v (p,true))
    rw [execute_scheduled_comparator v (layerValue a) p t]
    change _ = c.run (layerValue a) (if t then c.right else c.left)
    cases t <;> cases ed : c.ascending
    all_goals
      simp only [Comparator.run, ed, Bool.false_eq_true, ite_false, ite_true, eq_self, hn, hl, hr]
      simp only [ed, orientLayerLane] at h
    · exact h.2.trans (max_comm ..)
    · exact h.1
    · exact h.1.trans (min_comm ..)
    · exact h.2
  · rw [execute_scheduled_idle, layerValue_wire]
    congr 1
    funext i
    exact ha.2 p i

#print axioms eval_scheduledLayer_boundary
#print axioms scheduledOutput_values
end Mathproofs.MatrixExponent.Batcher

namespace Mathproofs.MatrixExponent.WordComparator

theorem value_injective (n : ℕ) : Function.Injective (value n) := by
  induction n with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro x y h
    have hx := value_lt_pow n (tail x)
    have hy := value_lt_pow n (tail y)
    have head : x 0 = y 0 := by
      cases a : x 0 <;> cases b : y 0 <;> simp [value, a, b] at h ⊢ <;> omega
    have rest : tail x = tail y := by
      apply ih
      simp only [value, head, Nat.add_left_cancel_iff] at h
      exact h
    funext i
    refine Fin.cases head (fun j => ?_) i
    exact congrFun rest j

#print axioms value_injective
end Mathproofs.MatrixExponent.WordComparator

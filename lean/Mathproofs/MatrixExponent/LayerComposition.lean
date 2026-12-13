import Mathproofs.MatrixExponent.LayerOutput

/-! Serial wiring of indexed Boolean layers. -/

namespace Mathproofs.MatrixExponent.Network

abbrev MidWire (m n : ℕ) := Fin m × Fin n

/-- The first output and second input are opposite ends of one wire. -/
def serialLayout (m n : ℕ) :
    (Σ _ : Bool, IndexedLayerPort m n) ≃
      IndexedLayerPort m n ⊕ (MidWire m n × Bool) where
  toFun
    | ⟨false, false, j, i⟩ => .inl (false,j,i)
    | ⟨false, true, j, i⟩ => .inr ((j,i),false)
    | ⟨true, false, j, i⟩ => .inr ((j,i),true)
    | ⟨true, true, j, i⟩ => .inl (true,j,i)
  invFun
    | .inl (false,j,i) => ⟨false,false,j,i⟩
    | .inl (true,j,i) => ⟨true,true,j,i⟩
    | .inr ((j,i),false) => ⟨false,true,j,i⟩
    | .inr ((j,i),true) => ⟨true,false,j,i⟩
  left_inv := by
    rintro ⟨a,b,j,i⟩
    cases a <;> cases b <;> rfl
  right_inv := by
    rintro (⟨a,j,i⟩ | ⟨⟨j,i⟩,a⟩) <;> cases a <;> rfl

def serialParts {R : Type*} {m n : ℕ}
    (G H : Network R (IndexedLayerPort m n)) : Bool → Network R (IndexedLayerPort m n)
  | false => G
  | true => H

def serial {R : Type*} {m n : ℕ} (G H : Network R (IndexedLayerPort m n)) :
    Network R (IndexedLayerPort m n) :=
  (parallel (serialParts G H)).glue (serialLayout m n)

open Classical in
theorem eval_serial {R : Type*} [CommSemiring R] {m n : ℕ}
    (G H : Network R (IndexedLayerPort m n)) (a b : LayerBits m n) :
    (serial G H).eval (layerBoundary a b) =
      ∑ u : MidWire m n → Bool,
        G.eval (layerBoundary a (fun j i => u (j,i))) *
          H.eval (layerBoundary (fun j i => u (j,i)) b) := by
  classical
  rw [serial, eval_glue]
  refine Finset.sum_equiv (Equiv.refl (MidWire m n → Bool)) (by simp) ?_
  intro u _
  simp only [Equiv.refl_apply]
  rw [eval_parallel, Fintype.prod_bool]
  have h0 : (fun p : IndexedLayerPort m n =>
      gluedExterior (serialLayout m n) (layerBoundary a b) u ⟨false,p⟩) =
      layerBoundary a (fun j i => u (j,i)) := by
    funext p
    rcases p with ⟨d,j,i⟩
    cases d <;> rfl
  have h1 : (fun p : IndexedLayerPort m n =>
      gluedExterior (serialLayout m n) (layerBoundary a b) u ⟨true,p⟩) =
      layerBoundary (fun j i => u (j,i)) b := by
    funext p
    rcases p with ⟨d,j,i⟩
    cases d <;> rfl
  simp only [h0, h1, serialParts, mul_comm]

theorem volume_serial {R : Type*} {m n : ℕ}
    (G H : Network R (IndexedLayerPort m n)) :
    (serial G H).volume + m*n = G.volume + H.volume := by
  have h := volume_glue (parallel (serialParts G H)) (serialLayout m n)
  simpa [serial, serialParts, volume_parallel, Fintype.sum_bool, Nat.add_comm] using h

open Classical in
theorem eval_serial_deterministic {R : Type*} [CommSemiring R] {m n : ℕ}
    (G H : Network R (IndexedLayerPort m n))
    (f g : LayerBits m n → LayerBits m n)
    (hg : ∀ a b, G.eval (layerBoundary a b) = if b = f a then 1 else 0)
    (hh : ∀ a b, H.eval (layerBoundary a b) = if b = g a then 1 else 0)
    (a b : LayerBits m n) :
    (serial G H).eval (layerBoundary a b) = if b = g (f a) then 1 else 0 := by
  classical
  rw [eval_serial]
  let p : MidWire m n → Bool := fun x => f a x.1 x.2
  rw [Finset.sum_eq_single p]
  · simp [p, hg, hh]
  · intro u _ hu
    have he : (fun j i => u (j,i)) ≠ f a := by
      intro eq
      apply hu
      funext x
      exact congrFun (congrFun eq x.1) x.2
    simp [hg, he]
  · simp

end Mathproofs.MatrixExponent.Network

namespace Mathproofs.MatrixExponent.Batcher
open Network

open Classical in
theorem eval_serial_scheduledLayers {R : Type*} [CommSemiring R]
    {m n : ℕ} {l t : List Comparator}
    (v : ValidLayer m l) (w : ValidLayer m t) (a b : LayerBits m n) :
    (serial (scheduledLayer (R := R) v n) (scheduledLayer w n)).eval (layerBoundary a b) =
      if b = scheduledOutput w (scheduledOutput v a) then 1 else 0 :=
  eval_serial_deterministic _ _ (scheduledOutput v) (scheduledOutput w)
    (eval_scheduledLayer_boundary v) (eval_scheduledLayer_boundary w) a b

end Mathproofs.MatrixExponent.Batcher

#print axioms Mathproofs.MatrixExponent.Network.eval_serial
#print axioms Mathproofs.MatrixExponent.Network.volume_serial
#print axioms Mathproofs.MatrixExponent.Network.eval_serial_deterministic
#print axioms Mathproofs.MatrixExponent.Batcher.eval_serial_scheduledLayers

namespace Mathproofs.MatrixExponent.Batcher
open Network

abbrev CheckedLevel (m : ℕ) := { l : List Comparator // ValidLayer m l }

theorem valid_emptyLayer (m : ℕ) : ValidLayer m [] := by simp [ValidLayer]

theorem layerValue_scheduledOutput {m n : ℕ} {l : List Comparator}
    (v : ValidLayer m l) (a : LayerBits m n) :
    layerValue (scheduledOutput v a) = execute l (layerValue a) := by
  funext i
  by_cases hi : i < m
  · exact (layerValue_wire (scheduledOutput v a) ⟨i,hi⟩).trans
      (scheduledOutput_values v a ⟨i,hi⟩)
  · rw [execute_layer_idle]
    · simp [layerValue, hi]
    · intro c hc
      have h := v.1 c hc
      have h₁ : c.left < c.right := h.1
      have h₂ : c.right < m := h.2
      constructor <;> omega

theorem scheduledOutput_empty {m n : ℕ} (a : LayerBits m n) :
    scheduledOutput (valid_emptyLayer m) a = a := by
  funext i
  apply WordComparator.value_injective n
  simpa [execute] using scheduledOutput_values (valid_emptyLayer m) a i

/-- The empty tail is an idle layer. It introduces no choice of output. -/
noncomputable def runLevelBits {m n : ℕ} : List (CheckedLevel m) → LayerBits m n → LayerBits m n
  | [], a => a
  | v :: tail, a => runLevelBits tail (scheduledOutput v.2 a)

noncomputable def levelNetwork {R : Type*} [CommSemiring R] {m n : ℕ} :
    List (CheckedLevel m) → Network R (IndexedLayerPort m n)
  | [] => scheduledLayer (valid_emptyLayer m) n
  | v :: tail => serial (scheduledLayer v.2 n) (levelNetwork tail)

open Classical in
theorem eval_levelNetwork {R : Type*} [CommSemiring R] {m n : ℕ}
    (levels : List (CheckedLevel m)) (a b : LayerBits m n) :
    (levelNetwork (R := R) levels).eval (layerBoundary a b) =
      if b = runLevelBits levels a then 1 else 0 := by
  induction levels generalizing a b with
  | nil =>
    by_cases he : b = a <;>
      simp [levelNetwork, runLevelBits, eval_scheduledLayer_boundary, scheduledOutput_empty, he]
  | cons v tail ih =>
    exact eval_serial_deterministic _ _ (scheduledOutput v.2) (runLevelBits tail)
      (eval_scheduledLayer_boundary v.2) ih a b

theorem volume_levelNetwork {R : Type*} [CommSemiring R] {m n : ℕ}
    (levels : List (CheckedLevel m)) (hn : 1 ≤ n) :
    (levelNetwork (R := R) levels : Network R (IndexedLayerPort m n)).volume ≤
      (levels.length+1)*(31*m*n) := by
  induction levels with
  | nil => simpa [levelNetwork] using volume_scheduledLayer (R := R) (valid_emptyLayer m) hn
  | cons v tail ih =>
    have h := volume_serial (scheduledLayer (R := R) v.2 n)
      (levelNetwork (R := R) (n := n) tail)
    have hv := volume_scheduledLayer (R := R) v.2 hn
    change (serial (scheduledLayer (R := R) v.2 n) (levelNetwork tail)).volume ≤
      (tail.length+1+1)*(31*m*n)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem runLevelBits_values {m n : ℕ} (levels : List (CheckedLevel m))
    (a : LayerBits m n) :
    layerValue (runLevelBits levels a) =
      execute (levels.map Subtype.val).flatten (layerValue a) := by
  induction levels generalizing a with
  | nil => rfl
  | cons v tail ih =>
    simp only [runLevelBits, List.map_cons, List.flatten_cons, execute_append]
    rw [ih, layerValue_scheduledOutput]

def sortingLevels (w : ℕ) (up : Bool) : List (CheckedLevel (2^w)) :=
  (sortLayers w up).attach.map (fun l => ⟨l.val,sortLayers_valid w up l.val l.property⟩)

@[simp] theorem sortingLevels_values (w : ℕ) (up : Bool) :
    (sortingLevels w up).map Subtype.val = sortLayers w up := by
  simp [sortingLevels, List.map_map, Function.comp_def]

@[simp] theorem sortingLevels_length (w : ℕ) (up : Bool) :
    (sortingLevels w up).length = (sortLayers w up).length := by
  simp [sortingLevels]

theorem wiredSorting_values (w n : ℕ) (up : Bool) (a : LayerBits (2^w) n) :
    layerValue (runLevelBits (sortingLevels w up) a) = execute (sort w up) (layerValue a) := by
  rw [runLevelBits_values, sortingLevels_values, execute_sortLayers]

end Mathproofs.MatrixExponent.Batcher

#print axioms Mathproofs.MatrixExponent.Batcher.eval_levelNetwork
#print axioms Mathproofs.MatrixExponent.Batcher.volume_levelNetwork
#print axioms Mathproofs.MatrixExponent.Batcher.wiredSorting_values

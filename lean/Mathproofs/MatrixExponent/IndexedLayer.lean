import Mathproofs.MatrixExponent.LayerNetwork

noncomputable section
namespace Mathproofs.MatrixExponent.Network
universe r
variable {R : Type r}

abbrev LayerWord (c f : ℕ) := (Fin c × Bool) ⊕ Fin f
abbrev IndexedLayerPort (m n : ℕ) := Bool × Fin m × Fin n

def orientLayerLane (descending lane : Bool) : Bool := xor descending lane

@[simp] theorem orientLayerLane_involutive (d b : Bool) :
    orientLayerLane d (orientLayerLane d b) = b := by cases d <;> cases b <;> rfl

def layerLocalPorts (n c f : ℕ) (descending : Fin c → Bool) :
    (Σ b : LayerBlocks n c f, LayerPorts n c f b) ≃ Bool × LayerWord c f × Fin n where
  toFun
    | ⟨.inl p, ((t,b),i)⟩ => (t,.inl (p,orientLayerLane (descending p) b),i)
    | ⟨.inr (p,i), t⟩ => (t.val = 1,.inr p,i)
  invFun
    | (t,.inl (p,b),i) => ⟨.inl p,((t,orientLayerLane (descending p) b),i)⟩
    | (t,.inr p,i) => ⟨.inr (p,i),if t then 1 else 0⟩
  left_inv := by
    rintro ⟨p,z⟩
    rcases p with p | ⟨p,i⟩
    · rcases z with ⟨⟨t,b⟩,i⟩
      simp only [orientLayerLane_involutive]
    · fin_cases z <;> rfl
  right_inv := by
    rintro ⟨t,p,i⟩
    rcases p with ⟨p,b⟩ | p
    · simp only [orientLayerLane_involutive]
    · cases t <;> rfl

def layerIndexedPorts {n c f m : ℕ} (words : LayerWord c f ≃ Fin m)
    (descending : Fin c → Bool) :
    (Σ b : LayerBlocks n c f, LayerPorts n c f b) ≃ IndexedLayerPort m n :=
  (layerLocalPorts n c f descending).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr words (Equiv.refl _)))

def indexedLayer [CommSemiring R] {n c f m : ℕ} (words : LayerWord c f ≃ Fin m)
    (descending : Fin c → Bool) : Network.{r,0,0,0} R (IndexedLayerPort m n) :=
  (layerNetwork n c f).relabel (layerIndexedPorts words descending)

theorem indexedLayer_wordCount {c f m : ℕ} (words : LayerWord c f ≃ Fin m) :
    m = c * 2 + f := by
  simpa [LayerWord, Fintype.card_sum, Fintype.card_prod] using
    (Fintype.card_congr words).symm

theorem volume_indexedLayer [CommSemiring R] {n c f m : ℕ}
    (words : LayerWord c f ≃ Fin m) (descending : Fin c → Bool) (hn : 1 ≤ n) :
    (indexedLayer (R := R) (n := n) words descending).volume ≤ 31*m*n := by
  rw [indexedLayer, volume_relabel_eq, indexedLayer_wordCount words]
  exact volume_layer_width_bound n c f hn

def indexedLayerAccept {n c f m : ℕ} (words : LayerWord c f ≃ Fin m)
    (descending : Fin c → Bool) (u : IndexedLayerPort m n → Bool) : Prop :=
  (∀ p : Fin c, exchangeAccept n (fun x =>
    u (x.1.1, words (.inl (p,orientLayerLane (descending p) x.1.2)),x.2))) ∧
  (∀ (p : Fin f) (i : Fin n), u (true,words (.inr p),i) = u (false,words (.inr p),i))

local instance {n c f m : ℕ} (words : LayerWord c f ≃ Fin m)
    (descending : Fin c → Bool) (u : IndexedLayerPort m n → Bool) :
    Decidable (indexedLayerAccept words descending u) := Classical.propDecidable _

theorem eval_indexedLayer [CommSemiring R] {n c f m : ℕ}
    (words : LayerWord c f ≃ Fin m) (descending : Fin c → Bool)
    (u : IndexedLayerPort m n → Bool) :
    (indexedLayer (R := R) words descending).eval u =
      if indexedLayerAccept words descending u then 1 else 0 := by
  classical
  rw [indexedLayer, eval_relabel, eval_layerNetwork]
  have h : layerAccept n c f (u ∘ layerIndexedPorts words descending) ↔
      indexedLayerAccept words descending u := by
    constructor
    · rintro ⟨hc,hf⟩
      exact ⟨hc,fun p i => hf (p,i)⟩
    · rintro ⟨hc,hf⟩
      exact ⟨hc,fun p => hf p.1 p.2⟩
  by_cases hc : indexedLayerAccept words descending u
  · rw [ite_eq_left (h.mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun hh => hc (h.mp hh)), ite_eq_right hc]

#print axioms indexedLayer_wordCount
#print axioms eval_indexedLayer
#print axioms volume_indexedLayer
end Mathproofs.MatrixExponent.Network

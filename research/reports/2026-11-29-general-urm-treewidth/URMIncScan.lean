import URMIncPack
import URMSlotRead

namespace URMForestLift.Reduction.Incidence
open Finset Summary.Bits Numbering
variable {U V Y E I : Type} [LinearOrder Y] [LinearOrder I]
    {h : Tree I Y} {A : Finset Y} {k : Y → U} {z : I → Cut.Score}
    {b n m j : ℕ}

theorem off_label {a : Finset Y} (inj : Function.Injective k)
    (x) (hx : x ∉ a) : ¬ labels a k (k x) := by
  rintro ⟨v,hv,eq⟩
  exact hx (inj eq ▸ hv)

theorem display_resize [LinearOrder V] [LinearOrder E]
    {g : Tree E V} {f : V → U} {w : E → ℕ ×ₗ Bool} {D T : Finset V}
    (card : D.card = b) (old : Finset V) (H : Finset E) (d : V → Bool)
    (u : V → ℕ) (φ : ℚ ↪o ℚ) (c : Compression w T g)
    (inj : Function.Injective f) (inj' : Function.Injective k)
    (vs : names c.tree f = names h k) (es : whole c.tree (scaled φ ∘ w) f = whole h z k)
    (slots : ∀ v y, f v = k y → (v ∈ D ↔ y ∈ A)) :
    let x := (Output.resize card (Output.entry D T old H d u w c)).2.2.1
    ∃ ψ, Displays (canonical x) ψ (f ∘ D.orderEmbOfFin card) h A k z ∧
      ∀ i, D.orderEmbOfFin card i ∈ T → Cut.scale ψ (vertexRank (canonical x) i) =
        Cut.scale φ (u (D.orderEmbOfFin card i)) := by
  subst b
  obtain ⟨θ,raw,pin⟩ := display_row T d u φ inj inj' vs es slots
  obtain ⟨ψ,res,rank⟩ := raw.canon
  exact ⟨ψ,res,fun i hi => (rank i (decide_eq_true hi)).trans (pin i)⟩

open RowJoin

/-- Relate the accepted scan to the uncompressed original forest.
Compress each by its own deterministic order, then decode the actual
resized and canonicalized output, including all live scores. -/
theorem scan_display (a d : Fin b → Bool) (u : RowJoin.V b n j → ℕ)
    (w : Fin m → ℕ ×ₗ Bool) (p : Fin m → RowJoin.V b n j × RowJoin.V b n j)
    (old : Finset (RowJoin.V b n j)) (φ : ℚ ↪o ℚ)
    {f : RowJoin.V b n j → U} (inj : Function.Injective f) (inj' : Function.Injective k)
    (lab : labels (terminals n j a) f = labels A k)
    (slots : ∀ v y, f v = k y → (v ∈ bag b n j ↔ y ∈ A))
    (orig : Compression z A h)
    (rel : Related (labels A k) (net p (scaled φ ∘ w) (decision p w) f) (whole h z k))
    {out} (hz : scanSlots a d u w p old = some out) :
    ∃ ψ, Displays (canonical out.2.2.1) ψ (fun i => f (embed b n j (.inl i)))
        orig.tree A k z ∧
      ∀ i, a i = true → Cut.scale ψ (vertexRank (canonical out.2.2.1) i) =
        Cut.scale φ (u (embed b n j (.inl i))) := by
  unfold scanSlots Output.runAll Output.emit at hz
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
  obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp hy
  have tr := c.trace.mapScores (scaled φ) ((Piece.move_strict φ).comp rational_strict)
  have small := reduce_net (B := labels (terminals n j a) f) tr inj
    (fun x _ => off_label inj x)
  rw [lab] at small
  have big := reduce_net (B := labels A k) orig.trace inj' (fun x _ => off_label inj' x)
  have both := small.symm.trans (rel.trans big)
  rw [← lab] at both
  obtain ⟨vs,es⟩ := rigidity inj inj' c.bag orig.bag c.done orig.done lab both
  obtain ⟨ψ,res,rank⟩ := display_resize (bag_card b n j) old univ (onBag false d)
    u φ c inj inj' vs es slots
  have eq : f ∘ (bag b n j).orderEmbOfFin (bag_card b n j) =
      fun i => f (embed b n j (.inl i)) := funext fun i => congrArg f (bag_index i)
  rw [eq] at res
  simp only [bag_index,terminals_mem] at rank
  exact ⟨ψ,res,rank⟩

end URMForestLift.Reduction.Incidence
#print axioms URMForestLift.Reduction.Incidence.off_label
#print axioms URMForestLift.Reduction.Incidence.display_resize
#print axioms URMForestLift.Reduction.Incidence.scan_display

import URMCutRename

namespace URMForestLift.Reduction.Cut
open Finset Summary.Bits Numbering
variable {B I V : Type} {b n m : ℕ}

/-- Decode a canonical output on the original rational scale. The
terminal map can select an arbitrary subset of active slots. -/
def Shows (x : Row b n m) (s : B → Fin b) (v : B → ℚ)
    (K : Finset ℚ) (F : Signature B) :=
  ∃ ψ : ℚ ↪o ℚ,
    (∀ a, ψ (vertexRank (canonical x) (s a) : ℚ) = v a) ∧
    readRanks (canonical x) ψ = K ∧ cuts (rowNet (canonical x) ψ) (side s n) = F

theorem shows_of_raw (x : Row b n m) (s : B → Fin b) {v : B → ℚ}
    {K : Finset ℚ} {F : Signature B} (φ : ℚ ↪o ℚ)
    (active : ∀ a, x.1 (s a) = true)
    (rank : ∀ a, φ (vertexRank x (s a) : ℚ) = v a)
    (read : readRanks x φ = K) (view : cuts (rowNet x φ) (side s n) = F) :
    Shows x s v K F := by
  obtain ⟨ψ,agree,image,eq⟩ := canonical_scale (B := B) x φ
  exact ⟨ψ,fun a => (agree _ (active a)).trans (rank a),image.trans read,(eq s).trans view⟩

def scale (φ : ℚ ↪o ℚ) (x : ℕ) := φ (x : ℚ)

/-- Undo rank packing on *every* token, including unused padding.
The next canonical permutation only needs agreement on live pins. -/
theorem unpack_scale {T : Type} [Fintype T] (r : T → ℕ) (φ : ℚ ↪o ℚ) :
    ∃ ψ : ℚ ↪o ℚ, ∀ i, ψ ((indexRank r i).val : ℚ) = scale φ (r i) := by
  apply Piece.align (fun i => ((indexRank r i).val : ℚ)) (scale φ ∘ r)
  intro i j
  simp only [Function.comp_apply,scale,φ.le_iff_le,Nat.cast_le]
  exact indexRank_le r i j

theorem unpack_ranks (x : Row b n m) (r : Token b m → ℕ)
    (eq : x.2.2.2.2 = indexRank r) (φ ψ : ℚ ↪o ℚ)
    (pin : ∀ i, ψ ((indexRank r i).val : ℚ) = scale φ (r i)) :
    readRanks x ψ = (univ.image (r ∘ token x.1)).image (scale φ) := by
  rw [readRanks_eq,image_image]
  apply image_congr
  intro i _
  rw [eq]
  exact pin _

variable [LinearOrder I] [LinearOrder V]

theorem unpack_inj (D : Finset V) (t : Tree I V) :
    Function.Injective (Output.unpack D t) := by
  have apart (i : Fin D.card) (j : Fin (t.vertices \ D).card) :
      D.orderEmbOfFin rfl i ≠ (t.vertices \ D).orderEmbOfFin rfl j := by
    intro e
    exact (mem_sdiff.mp ((t.vertices \ D).orderEmbOfFin_mem rfl j)).2
      (e ▸ D.orderEmbOfFin_mem rfl i)
  rintro (i|i) (j|j) eq
  · exact congrArg Sum.inl ((D.orderEmbOfFin rfl).injective eq)
  · exact (apart i j eq).elim
  · exact (apart j i eq.symm).elim
  · exact congrArg Sum.inr (((t.vertices \ D).orderEmbOfFin rfl).injective eq)

def treeNet (t : Tree I V) (w : I → Score) : Net I V :=
  ⟨t.ends,w,fun i => i ∈ t.edges⟩

theorem pack (D A : Finset V) (t : Tree I V) (d : V → Bool) (u : V → ℕ)
    (w : I → ℕ ×ₗ Bool) (φ : ℚ ↪o ℚ) (s : B → Fin D.card)
    (sub : A ⊆ D) (hit : ∀ x, D.orderEmbOfFin rfl (s x) ∈ A) :
    Shows (Output.row D A t d u w) s (fun x => scale φ (u (D.orderEmbOfFin rfl (s x))))
      ((Output.values A t.edges u w).image (scale φ))
      (cuts (treeNet t (scaled φ ∘ w)) (D.orderEmbOfFin rfl ∘ s)) := by
  let r := Output.ranks D t u w
  let x := Output.row D A t d u w
  obtain ⟨ψ,hψ⟩ := unpack_scale r φ
  refine shows_of_raw x s ψ (fun a => decide_eq_true (hit a))
    (fun a => hψ (.inl (s a))) ?_ ?_
  · rw [unpack_ranks x r rfl φ ψ hψ]
    exact congrArg (fun S : Finset ℕ => S.image (scale φ)) (Output.pin_values D A t sub u w)
  refine rename_cuts _ _ _ _ (Output.unpack D t) (t.edges.orderEmbOfFin rfl) (unpack_inj D t)
    (fun _ => rfl) (fun i _ => t.edges.orderEmbOfFin_mem rfl i) ?_
    (fun i => .inl (Output.endpoints_spec D t i)) ?_
  · intro j hj
    exact ⟨(t.edges.orderIsoOfFin rfl).symm ⟨j,hj⟩,trivial,Output.unindex t.edges ⟨j,hj⟩⟩
  · intro i
    let e := t.edges.orderEmbOfFin rfl i
    change toLex (scale φ (ofLex (w e)).1,(ofLex (w e)).2) =
      toLex (ψ ((indexRank r (.inr i)).val : ℚ),!(!(ofLex (w e)).2))
    rw [hψ,Bool.not_not] <;> rfl

theorem pack_resize (D A old : Finset V) (H : Finset I) (d : V → Bool) (u : V → ℕ)
    (w : I → ℕ ×ₗ Bool) {g : Tree I V} (c : Compression w A g)
    (φ : ℚ ↪o ℚ) (h : D.card = b) (s : B → Fin b)
    (sub : A ⊆ D) (hit : ∀ x, D.orderEmbOfFin h (s x) ∈ A) :
    Shows (Output.resize h (Output.entry D A old H d u w c)).2.2.1 s
      (fun x => scale φ (u (D.orderEmbOfFin h (s x))))
      ((Output.values A c.tree.edges u w).image (scale φ))
      (cuts (treeNet c.tree (scaled φ ∘ w)) (D.orderEmbOfFin h ∘ s)) := by
  subst b
  exact pack D A c.tree d u w φ s sub hit

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.shows_of_raw
#print axioms URMForestLift.Reduction.Cut.unpack_scale
#print axioms URMForestLift.Reduction.Cut.unpack_ranks
#print axioms URMForestLift.Reduction.Cut.unpack_inj
#print axioms URMForestLift.Reduction.Cut.pack
#print axioms URMForestLift.Reduction.Cut.pack_resize

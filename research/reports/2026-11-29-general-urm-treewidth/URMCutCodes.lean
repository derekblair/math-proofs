import URMCutIntro
import URMCutJoin

namespace URMForestLift.Reduction.Cut
open Finset Summary.Bits
variable {b n m k j : ℕ}

def readPin (x : Row b n m) (φ : ℚ ↪o ℚ) (i : Token b m) :=
  scale φ (x.2.2.2.2 i).val

theorem respects {I : Type} (x : Row b n m) (φ : ℚ ↪o ℚ)
    (a : Fin b → Bool) (ha : a = x.1) (f : Fin m → I)
    (u : Pins a I → ℚ)
    (eq : ∀ i, u (expose a f i) = readPin x φ (token a i)) :
    Respects a (Summary.Bits.decode x) f u := by
  subst a
  intro i j
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,eq,eq,pin_le]
  simp only [readPin,scale,φ.le_iff_le,Nat.cast_le,Fin.le_def]

theorem code_scale {I : Type} [Fintype I] (c : Code I) (u : I → ℚ)
    (eq : ∀ i j, c i ≤ c j ↔ u i ≤ u j) :
    ∃ θ : ℚ ↪o ℚ, ∀ i, scale θ (c i).val = u i := by
  apply Piece.align (fun i => ((c i).val : ℚ)) u
  intro i j
  rw [Nat.cast_le]
  exact eq i j

theorem intro_code (x : Row b n m) (φ : ℚ ↪o ℚ) (i : Fin b) (r : ℚ) :
    ∃ (c : ↥(Introduce.cells x)) (θ : ℚ ↪o ℚ),
      (∀ z : Pins x.1 (Fin m), readPin x φ (token x.1 z) =
        scale θ (c.val (expose x.1 some z)).val) ∧
      scale θ (Introduce.value x i c (.inl i)) = r := by
  let u : Introduce.Domain x → ℚ :=
    Sum.elim (fun a => readPin x φ (.inl a.val))
      (fun e => e.elim r (fun j => readPin x φ (.inr j)))
  have ok (z : Pins x.1 (Fin m)) : u (expose x.1 some z) = readPin x φ (token x.1 z) := by
    cases z <;> rfl
  obtain ⟨c,⟨mem,cmp⟩,_⟩ := Introduce.unique x u (respects x φ _ rfl some u ok)
  obtain ⟨θ,pin⟩ := code_scale c u cmp
  refine ⟨⟨c,mem⟩,θ,fun z => (ok z).symm.trans (pin _).symm,?_⟩
  rw [Introduce.value,if_pos rfl]
  exact pin (.inr none)

/-- The two occurrence blocks keep their own numeric scores. Their
only common pins are active slots, whose values must already agree. -/
theorem join_code (x : Row b n m) (y : Row b k j) (φ ψ : ℚ ↪o ℚ)
    (ok : Summary.Bits.Compatible x.1 (Summary.Bits.decode x) (Summary.Bits.decode y))
    (same : ∀ i, x.1 i = true → scale φ (vertexRank x i) = scale ψ (vertexRank y i)) :
    ∃ (c : ↥(RowJoin.orders x y)) (θ : ℚ ↪o ℚ),
      (∀ i : Pins x.1 (Fin m), readPin x φ (token x.1 i) =
        scale θ (c.val (expose x.1 Sum.inl i)).val) ∧
      (∀ i : Pins x.1 (Fin j), readPin y ψ (token x.1 i) =
        scale θ (c.val (expose x.1 Sum.inr i)).val) := by
  let u : Pins x.1 (Fin m ⊕ Fin j) → ℚ :=
    Sum.elim (fun a => readPin x φ (.inl a.val))
      (Sum.elim (fun i => readPin x φ (.inr i)) (fun i => readPin y ψ (.inr i)))
  have l (i : Pins x.1 (Fin m)) :
      u (expose x.1 Sum.inl i) = readPin x φ (token x.1 i) := by cases i <;> rfl
  have r (i : Pins x.1 (Fin j)) :
      u (expose x.1 Sum.inr i) = readPin y ψ (token x.1 i) := by
    cases i with
    | inl a => exact same _ a.property
    | inr i => rfl
  obtain ⟨c,⟨mem,cmp⟩,_⟩ := join_unique x.1 (Summary.Bits.decode x) (Summary.Bits.decode y) u ok
    (respects x φ _ rfl Sum.inl u l)
    (respects y ψ _ (funext fun i => (ok i).2.1.symm) Sum.inr u r)
  obtain ⟨θ,pin⟩ := code_scale c u cmp
  exact ⟨⟨c,mem⟩,θ,fun i => (l i).symm.trans (pin _).symm,
    fun i => (r i).symm.trans (pin _).symm⟩

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.respects
#print axioms URMForestLift.Reduction.Cut.code_scale
#print axioms URMForestLift.Reduction.Cut.intro_code
#print axioms URMForestLift.Reduction.Cut.join_code

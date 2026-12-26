import URMInflateJoin

namespace URMForestLift.Reduction.Numbering
open Piece
variable {E U V : Type} {m n : ℕ} {a c : Set E}

/-- Put unused padded vertices in their own summand. Even an empty
graph can interpret a positive block of reserved slots this way. -/
def padded (f : V → Option U) (x : V) : U ⊕ V :=
  (f x).elim (.inr x) Sum.inl

def PartialInjection (f : V → Option U) :=
  ∀ x y u, f x = some u → f y = some u → x = y

theorem padded_inj {f : V → Option U} (hf : PartialInjection f) :
    Function.Injective (padded f) := by
  intro x y eq
  cases hx : f x with
  | none =>
    cases hy : f y <;> simp [padded,hx,hy] at eq
    exact eq
  | some u =>
    cases hy : f y with
    | none => simp [padded,hx,hy] at eq
    | some v =>
      have e : u = v := by simpa [padded,hx,hy] using eq
      subst v
      exact hf _ _ _ hx hy

theorem padded_pair {f : V → Option U} (p : V × V) (q : U × U)
    (matchP : Same (p.map f f) (q.map some some)) :
    Same (p.map (padded f) (padded f)) (q.map Sum.inl Sum.inl) := by
  rcases matchP with h|h
  · left
    obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
    change f p.1 = some q.1 at h₁
    change f p.2 = some q.2 at h₂
    simp [Prod.map,padded,h₁,h₂]
  · right
    obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
    change f p.1 = some q.2 at h₁
    change f p.2 = some q.1 at h₂
    simp [Prod.map,padded,h₁,h₂,Prod.swap]

/-- Construct the occurrence bijection from the two child enumerations.
For edge introduction the second block is a singleton. -/
noncomputable def blocks (dis : Disjoint a c) (l : Fin m ≃ ↥a) (r : Fin n ≃ ↥c) :
    Fin (m+n) ≃ ↥(a ∪ c) :=
  let tag : (↥a ⊕ ↥c) ≃ Subtype (inputs a : E ⊕ ↥c → Prop) :=
    { toFun := fun i => match i with
        | .inl x => ⟨.inl x.val,x.property⟩
        | .inr y => ⟨.inr y,trivial⟩
      invFun := fun j => match j with
        | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
        | ⟨.inr y,_⟩ => .inr y
      left_inv := by rintro (x|y) <;> rfl
      right_inv := by rintro ⟨x|y,h⟩ <;> rfl }
  finSumFinEquiv.symm.trans ((Equiv.sumCongr l r).trans
    (tag.trans (Equiv.ofBijective _ (forgetTag_bij dis))))

theorem blocks_left (dis : Disjoint a c) (l : Fin m ≃ ↥a) (r : Fin n ≃ ↥c) (i : Fin m) :
    (blocks dis l r (finSumFinEquiv (.inl i : Fin m ⊕ Fin n))).val = (l i).val := by
  unfold blocks
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply] <;> rfl

theorem blocks_right (dis : Disjoint a c) (l : Fin m ≃ ↥a) (r : Fin n ≃ ↥c) (i : Fin n) :
    (blocks dis l r (finSumFinEquiv (.inr i : Fin m ⊕ Fin n))).val = (r i).val := by
  unfold blocks
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply] <;> rfl

/-- The names refer only to live occurrences. For vertices, a partial
decoding suffices. Relative comparisons and flags suffice for scores. -/
structure Presentation (P : Fin m → V × V) (S : Fin m → ℕ ×ₗ Bool)
    (q : E → U × U) (w : E → ℚ ×ₗ Bool) (a : Set E) where
  name : Fin m ≃ ↥a
  slot : V → Option U
  inj : PartialInjection slot
  ends : ∀ i, Same ((P i).map slot slot) ((q (name i).val).map some some)
  order : ∀ i j, S i ≤ S j → w (name i).val ≤ w (name j).val
  flag : ∀ i, (ofLex (S i)).2 = (ofLex (w (name i).val)).2

def Preserved (w : E → ℚ ×ₗ Bool) (a : Set E) (s : E → Prop) :=
  ∀ i ∈ a, (ofLex (w i)).2 = false → s i

theorem union_preserved (w : E → ℚ ×ₗ Bool) (a c : Set E) (s : E → Prop) :
    Preserved w (a ∪ c) s ↔ Preserved w a s ∧ Preserved w c s := by
  simp only [Preserved,Set.mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi),fun i hi => h i (.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

variable [LinearOrder V] [Fintype V] {P : Fin m → V × V} {S : Fin m → ℕ ×ₗ Bool}
    {q : E → U × U} {w : E → ℚ ×ₗ Bool}

theorem Presentation.scan (code : Presentation P S q w a) :
    ∃ s, On q w a s ∧ (∀ i, s (code.name i).val ↔ decision P S i) ∧
      ((∀ i, (ofLex (S i)).2 = false → decision P S i) ↔ Preserved w a s) := by
  let slot : V ↪ U ⊕ V := ⟨padded code.slot,padded_inj code.inj⟩
  let orig : U ↪ U ⊕ V := ⟨Sum.inl,fun _ _ eq => Sum.inl.inj eq⟩
  obtain ⟨s,run,get⟩ := deliver P S (Q := q) (v := w) code.name slot orig
    (fun i => padded_pair _ _ (code.ends i)) code.order
  refine ⟨s,run,get,?_⟩
  constructor
  · intro good e he sel
    obtain ⟨i,hi⟩ := code.name.surjective ⟨e,he⟩
    have eq : (code.name i).val = e := congrArg Subtype.val hi
    rw [← eq]
    exact (get i).mpr (good i (by rw [code.flag,eq]; exact sel))
  · intro good i sel
    exact (get i).mp (good _ (code.name i).property ((code.flag i).symm.trans sel))

end URMForestLift.Reduction.Numbering
#print axioms URMForestLift.Reduction.Numbering.padded_inj
#print axioms URMForestLift.Reduction.Numbering.padded_pair
#print axioms URMForestLift.Reduction.Numbering.blocks_left
#print axioms URMForestLift.Reduction.Numbering.blocks_right
#print axioms URMForestLift.Reduction.Numbering.union_preserved
#print axioms URMForestLift.Reduction.Numbering.Presentation.scan

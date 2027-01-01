import URMCutGlue
import URMRowNames

namespace URMForestLift.Reduction.Cut
open Summary.Bits RowJoin Numbering
variable {B I U : Type} {b n k m j : ℕ}

def all (p : I → U × U) (w : I → Score) : Net I U := ⟨p,w,fun _ => True⟩

def side (s : B → Fin b) (n : ℕ) : B → Vertex b n := fun x => .inl (s x)

def common (s : B → Fin b) (n k : ℕ) : B → V b n k :=
  fun x => embed b n k (.inl (s x))

def blockL (k : ℕ) (v : Vertex b n) : V b n k := embed b n k (v.map id Sum.inl)
def blockR (n : ℕ) (v : Vertex b k) : V b n k := embed b n k (v.map id Sum.inr)

def first (j : ℕ) (i : Fin m) : Fin (m+j) := finSumFinEquiv (.inl i : Fin m ⊕ Fin j)
def second (m : ℕ) (i : Fin j) : Fin (m+j) := finSumFinEquiv (.inr i : Fin m ⊕ Fin j)

def supported (s : B → Fin b) (v : Vertex b k) : Prop :=
  Sum.elim (fun i => ∃ x, s x = i) (fun _ => True) v

theorem glue_blocks (s : B → Fin b) (l : Fin m → Vertex b n × Vertex b n)
    (r : Fin j → Vertex b k × Vertex b k) (w : Fin m → Score) (u : Fin j → Score)
    (P : Fin (m+j) → V b n k × V b n k) (W : Fin (m+j) → Score)
    (left : ∀ i, P (first j i) = (l i).map (blockL k) (blockL k) ∧ W (first j i) = w i)
    (right : ∀ i, P (second m i) = (r i).map (blockR n) (blockR n) ∧ W (second m i) = u i)
    (live : ∀ i, supported s (r i).1 ∧ supported s (r i).2) :
    Glue (all l w) (side s n) (all r u) (side s k) (all P W) (common s n k)
      (first j) (second m) := by
  constructor
  · intro a d
    refine ⟨fun i => Sum.elim a d (finSumFinEquiv.symm i),?_,?_⟩
    · intro i _
      simp [first]
    · intro i _
      simp [second]
  intro t d c
  have eqL (f : V b n k → Bool) (i : Fin m) :
      delta (all P W) f (first j i) = delta (all l w) (f ∘ blockL k) i := by
    change flip (f (P (first j i)).1) (f (P (first j i)).2) = _
    rw [(left i).1] <;> rfl
  have eqR (f : V b n k → Bool) (i : Fin j) :
      delta (all P W) f (second m i) = delta (all r u) (f ∘ blockR n) i := by
    change flip (f (P (second m i)).1) (f (P (second m i)).2) = _
    rw [(right i).1] <;> rfl
  constructor
  · rintro ⟨f,hf,hc⟩
    refine ⟨⟨f ∘ blockL k,?_,hc⟩,⟨f ∘ blockR n,?_,hc⟩⟩
    · intro i _ le
      have h := hf (first j i) trivial
      change (t ≤ W (first j i) → delta (all P W) f (first j i) =
        if W (first j i) = t then d (first j i) else false) at h
      rw [eqL,(left i).2] at h
      exact h le
    · intro i _ le
      have h := hf (second m i) trivial
      change (t ≤ W (second m i) → delta (all P W) f (second m i) =
        if W (second m i) = t then d (second m i) else false) at h
      rw [eqR,(right i).2] at h
      exact h le
  · rintro ⟨⟨f,hf,hc⟩,⟨g,hg,hd⟩⟩
    let z := fun y : V b n k => Sum.elim (fun i => f (.inl i))
      (Sum.elim (fun i => f (.inr i)) (fun i => g (.inr i))) ((embed b n k).symm y)
    have zl (x : Vertex b n) : z (blockL k x) = f x := by
      cases x <;> simp [z,blockL]
    have zr (x : Vertex b k) (hx : supported s x) : z (blockR n x) = g x := by
      cases x with
      | inl i =>
        obtain ⟨x,rfl⟩ := hx
        simpa [z,blockR,side] using (hc x).trans (hd x).symm
      | inr i => simp [z,blockR]
    refine ⟨z,?_,fun x => (zl (.inl (s x))).trans (hc x)⟩
    intro e _ le
    change t ≤ W e at le
    change _ = if W e = t then d e else false
    obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin j ≃ _).surjective e
    cases i with
    | inl i =>
      rw [show finSumFinEquiv (.inl i : Fin m ⊕ Fin j) = first j i from rfl] at le ⊢
      rw [(left i).2] at le ⊢
      rw [eqL,show z ∘ blockL k = f from funext zl]
      exact hf i trivial le
    | inr i =>
      rw [show finSumFinEquiv (.inr i : Fin m ⊕ Fin j) = second m i from rfl] at le ⊢
      rw [(right i).2] at le ⊢
      rw [eqR]
      change flip (z (blockR n (r i).1)) (z (blockR n (r i).2)) = _
      rw [zr _ (live i).1,zr _ (live i).2]
      exact hg i trivial le

/-- The child rows are interpreted on the branch scale, before any
contractions. Only active slots need to index the common terminals. -/
theorem glue_join (s : B → Fin b) (x : Row b n m) (y : Row b k j) (c : ↥(orders x y))
    (φ : ℚ ↪o ℚ) (hy : Clean y) (cover : ∀ i, y.1 i = true → ∃ v, s v = i) :
    Glue (all x.2.2.1 (fun i => toLex (φ ((c.val (.inr (.inl i))).val : ℚ),!x.2.2.2.1 i)))
      (side s n)
      (all y.2.2.1 (fun i => toLex (φ ((c.val (.inr (.inr i))).val : ℚ),!y.2.2.2.1 i)))
      (side s k)
      (all (ends x y) (scaled φ ∘ weights x y c)) (common s n k)
      (first j) (second m) := by
  apply glue_blocks
  · intro i
    constructor
    · simp only [ends,first,Equiv.symm_apply_apply] <;> rfl
    · rw [Function.comp_apply,first,weight_pin] <;> rfl
  · intro i
    constructor
    · simp only [ends,second,Equiv.symm_apply_apply] <;> rfl
    · rw [Function.comp_apply,second,weight_pin] <;> rfl
  · exact clean_map y hy id (supported s) cover (fun _ => trivial)

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.glue_blocks
#print axioms URMForestLift.Reduction.Cut.glue_join

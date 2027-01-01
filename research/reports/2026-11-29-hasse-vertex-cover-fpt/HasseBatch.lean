import HasseCount

/-! Count the stages of a shared-array evaluation. Each child
entry is materialized once, including a scalar at level zero.
The successive square solves use the preceding array as a whole.
A stage is an algebraic operation on an array, not a bit step. -/
namespace HasseCounting
open CoMoMActualLoop CoMoMActualStep CoMoMRecursiveEvaluator
open VertexCoverMoments CoMoMSquareSystem

structure Job where
  value : ℚ
  stages : ℕ

variable {K : Type} [Fintype K] [DecidableEq K]

section Layer
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def update (D : K → Coord J → ℚ) (m : K → ℕ) (N : J → ℤ)
    (base : Unknown J K → ℚ) : ℕ → (Unknown J K → ℚ)
  | 0 => base
  | i+1 => exactArraySolve (inactiveD D) (fun k => (m k : ℚ))
      (activeRhs D m N i (update D m N base i))

noncomputable def layer (D : K → Coord J → ℚ) (m : K → ℕ) (N : J → ℤ)
    (oracle : (K → ℕ) → (J →₀ ℤ) → Job) (v : ℕ) : Job :=
  let z : OffsetLE J (Fintype.card K) := ⟨0,by simp [CoMoMContraction.deg]⟩
  let first := oracle m (inactiveTarget N z.val)
  let cells := fun u : Unknown J K => oracle (bump m u.1) (inactiveTarget N u.2.val)
  let ans := match v with
    | 0 => first.value
    | i+1 => oldBase D m i (update D m N (fun u => (cells u).value) i) z
  ⟨ans,first.stages+(∑ u, (cells u).stages)+(v+1)⟩

theorem layer_exact (D : K → Coord J → ℚ) (m : K → ℕ) (N : J → ℤ)
    (oracle : (K → ℕ) → (J →₀ ℤ) → Job) (v : ℕ) :
    (layer D m N oracle v).value =
      activeValueWith D m N (fun a b => (oracle a b).value) v
        ⟨0,by simp [CoMoMContraction.deg]⟩ := by
  have h (i : ℕ) :
      update D m N (fun u => (oracle (bump m u.1) (inactiveTarget N u.2.val)).value) i =
        activeRunWith D m N (fun a b => (oracle a b).value) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [update,activeRunWith,ih]
  cases v with
  | zero => rfl
  | succ i => simp only [layer,h,activeValueWith]

end Layer

noncomputable def batch : (r : ℕ) → (K → Alphabet r → ℚ) → (K → ℕ) →
    (Alphabet r →₀ ℤ) → Job
  | 0, _, _, _ => ⟨1,1⟩
  | r+1, D, m, p =>
    if 0 ≤ p (active (Alphabet r)) then
      layer D m (fun i => p (Sum.inl i)) (batch r (inactiveD D)) (p (active (Alphabet r))).toNat
    else ⟨0,1⟩

theorem batch_exact (r : ℕ) (D : K → Alphabet r → ℚ) (m : K → ℕ) (p : Alphabet r →₀ ℤ) :
    (batch r D m p).value = evaluate r D m p := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    rw [batch,evaluate]
    split
    · erw [layer_exact (J := Alphabet r)]
      exact congrArg (fun g => activeValueWith D m (fun i => p (Sum.inl i)) g
        (p (active (Alphabet r))).toNat ⟨0,by simp [CoMoMContraction.deg]⟩)
        (funext fun a => funext fun b => ih (inactiveD D) a b)
    · rfl

end HasseCounting

import HasseExecutableLoop

/-! Ordinary functions store the signed target. There is no
need to construct an abstract finitely supported function at run
time. The recursion is structural on the number of columns. -/
namespace HasseCounting.Exec
open CoMoMActualStep CoMoMActualLoop CoMoMSquareSystem CoMoMRecursiveEvaluator

variable {K : Type} [Fintype K] [DecidableEq K]

def point : (r : ℕ) → (K → Alphabet r → ℚ) → (K → ℕ) → (Alphabet r → ℤ) → ℚ
  | 0, _, _, _ => 1
  | r+1, D, m, p =>
    let N := fun i : Alphabet r => p (Sum.inl i)
    let child := point r (inactiveD D)
    let v := p (active (Alphabet r))
    if 0 ≤ v then
      match v.toNat with
      | 0 => child m N
      | s+1 => base (J := Alphabet r) D m s (read (run D m N child s))
          ⟨0,by simp [CoMoMContraction.deg]⟩
    else 0

theorem point_eq (r : ℕ) (D : K → Alphabet r → ℚ) (good : Admissible r D)
    (m : K → ℕ) (hm : ∀ k, m k ≠ 0) (p : Alphabet r →₀ ℤ) :
    point r D m p = evaluate r D m p := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    rw [Admissible] at good
    let N := fun i : Alphabet r => p (Sum.inl i)
    let child := point r (inactiveD D)
    have aux (v : ℕ) :
        (match v with
          | 0 => child m N
          | s+1 => base (J := Alphabet r) D m s (read (run D m N child s))
              ⟨0,by simp [CoMoMContraction.deg]⟩) =
        activeValueWith (I := Alphabet r) D m N (evaluate r (inactiveD D)) v
          ⟨0,by simp [CoMoMContraction.deg]⟩ := by
      cases v with
      | zero =>
        have e : (⇑(inactiveTarget N 0)) = N := by
          funext i
          simp
        exact (congrArg (child m) e.symm).trans (ih _ good.2 m hm (inactiveTarget N 0))
      | succ s =>
        have g := run_eq (J := Alphabet r) D m N child _ (ih _ good.2) hm good.1 s
        dsimp only
        erw [g]
        rfl
    rw [point,evaluate]
    split
    · exact aux _
    · rfl

end HasseCounting.Exec

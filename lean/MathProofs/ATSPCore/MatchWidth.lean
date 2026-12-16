import MathProofs.ATSPCore.Register

/-! Every padded round loses at most two bits of headroom. Comparisons use four more bits. -/
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

variable [Fintype V]

def Small (w : X → Hungarian.Table V) (s : X → State V) (k : ℕ) :=
  ∀ x, Hungarian.Priced univ univ (w x) (2^k) ∧
    Hungarian.Within univ univ (s x).t.d (2^k)

lemma Small.mono (a : Small w s k) (e : k ≤ B) : Small w s B := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) e
  exact fun x => ⟨fun i hi j hj => ((a x).1 i hi j hj).trans h,
    fun i hi => ((a x).2.1 i hi).trans h, fun j hj => ((a x).2.2 j hj).trans h⟩

lemma Small.next [DecidableEq V] [Emit.Enum V] (a : Small w s k) (U : X → Finset V) :
    Small w (fun x => advance (w x) (U x) (s x)) (k+2) := by
  intro x
  have h := a.mono (Nat.le_add_right k 2) x
  refine ⟨h.1,?_⟩
  dsimp only [advance]
  split
  · cases pivot (w x) (U x) (s x) with
    | none => exact h.2
    | some z =>
      obtain ⟨i,j⟩ := z
      have g := Hungarian.raise_bound (t := (s x).t) (a x).1 (a x).2
        (mem_univ i) (mem_univ j)
      rw [show (2:ℤ)^(k+2) = 4*2^k by ring]
      dsimp only
      cases holder (s x) i j <;> exact g
  exact h.2

lemma Small.slack (a : Small w s k) (x : X) (e : V × V) :
    |Hungarian.slack (w x) (s x).t e| ≤ 3*2^k := by
  have c := abs_le.mp ((a x).1 e.1 (mem_univ _) e.2 (mem_univ _))
  have p := abs_le.mp ((a x).2.1 e.1 (mem_univ _))
  have q := abs_le.mp ((a x).2.2 e.2 (mem_univ _))
  rw [Hungarian.slack,abs_le]
  omega

lemma Small.diff (a : Small w s k) (room : k+4 ≤ B) (x : X) (e f : V × V) :
    fits (Hungarian.slack (w x) (s x).t e - Hungarian.slack (w x) (s x).t f) B := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) room
  rw [show (2:ℤ)^(k+4) = 16*2^k by ring] at h
  have := abs_le.mp (a.slack x e)
  have := abs_le.mp (a.slack x f)
  have : 0 < (2:ℤ)^k := by positivity
  unfold fits
  omega

end ATSPCore.Chip

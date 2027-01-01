import MathProofs.HasseJump.BagGuideFlow
import MathProofs.HasseJump.BagGuideNetwork
import MathProofs.HasseJump.BagGuideWork

/-! # Minimum additional deletions by residual search

Solve each admissible colouring once. The union of the answers can omit
nonminimum cuts and tied minima. Nonemptiness agrees with the first test.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour

variable {n t : ℕ} {G : Fin n → Fin n → Bool} {U W Z A S : Area n}

def solve (G : Fin n → Fin n → Bool) (U W : Area n) (t : ℕ) (Z A : Area n) :=
  Flow.run source sink (t - Z.card + 1) (network G U W t Z A)

def flowExtra (G : Fin n → Fin n → Bool) (U W : Area n) (t : ℕ) (Z A : Area n) :=
  (solve G U W t Z A).1.map fun T => inputs U Z T \ outputs U Z T

theorem flowExtra_spec (sub : W ⊆ U) (q : (Z,A) ∈ queries W t) :
    match flowExtra G U W t Z A with
    | none => ∀ X, ¬ Cuts G U W t Z A X
    | some X => Cuts G U W t Z A X ∧ ∀ Y, Cuts G U W t Z A Y → X.card ≤ Y.card := by
  have lift (Y : Area n) (cut : Cuts G U W t Z A Y) :
      ∃ T, source ∈ T ∧ sink ∉ T ∧ Flow.cap T (network G U W t Z A) = Y.card := by
    obtain ⟨I,O,h,eq⟩ := Cuts.shore cut q sub
    rw [← eq]
    exact Shore.network_cut h
  obtain ⟨res, cnt, _⟩ := Flow.run_spec source sink (t - Z.card + 1) (network G U W t Z A)
  unfold flowExtra solve
  cases e : (Flow.run source sink (t - Z.card + 1) (network G U W t Z A)).1 with
  | none =>
    rw [e] at res
    obtain ⟨_, low⟩ := res
    intro X cut
    obtain ⟨T,a,b,size⟩ := lift X cut
    have h := low T a b
    have le := cut.2.1
    omega
  | some T =>
    rw [e] at res
    obtain ⟨a,b,eq,low⟩ := res
    obtain ⟨shore, size⟩ := network_shore (G := G) q sub a b (by omega)
    refine ⟨Shore.cut shore q, fun Y cut => ?_⟩
    obtain ⟨R,u,v,card⟩ := lift Y cut
    exact size.le.trans ((low R u v).trans_eq card)

def flowSets (G : Fin n → Fin n → Bool) (U W : Area n) (t : ℕ) : Finset (Area n) :=
  (queries W t).biUnion fun c =>
    match flowExtra G U W t c.1 c.2 with
    | some X => {c.1 ∪ X}
    | none => ∅

theorem flowSets_subset (sub : W ⊆ U) : flowSets G U W t ⊆ firstSets G U W t := by
  intro S mem
  obtain ⟨⟨Z,A⟩, q, h⟩ := mem_biUnion.mp mem
  have ok := flowExtra_spec (G := G) sub q
  dsimp only at h
  cases e : flowExtra G U W t Z A with
  | none => simp [e] at h
  | some X =>
    rw [e] at ok h
    exact mem_biUnion.mpr ⟨(Z,A), q, mem_image.mpr
      ⟨X, mem_cutList.mpr ok.1, (mem_singleton.mp h).symm⟩⟩

theorem flowSets_iff (sub : W ⊆ U) :
    (flowSets G U W t).Nonempty ↔ First (induced G U) W t := by
  refine ⟨fun h => firstSets_iff.mp (h.mono (flowSets_subset sub)), fun h => ?_⟩
  obtain ⟨⟨Z,A⟩, q, Y, cut⟩ := h.normal
  have ok := flowExtra_spec (G := G) sub q
  cases e : flowExtra G U W t Z A with
  | none => rw [e] at ok; exact (ok Y cut).elim
  | some X =>
    refine ⟨Z ∪ X, mem_biUnion.mpr ⟨(Z,A), q, ?_⟩⟩
    simp [e]

def arcWork (G : Fin n → Fin n → Bool) (U W : Area n) (t : ℕ) :=
  ∑ c ∈ queries W t, (solve G U W t c.1 c.2).2.2

def scanBound (n t : ℕ) := (2*n+1) * ((3*n+n*n)*(t+1)+n+1)

theorem arcWork_le (G : Fin n → Fin n → Bool) (U W : Area n) (t : ℕ) :
    arcWork G U W t ≤ trials W t * scanBound n t := by
  rw [arcWork, trials, sum_mul]
  apply sum_le_sum
  intro c _
  apply (Flow.run_cost source sink (t - c.1.card + 1) (network G U W t c.1 c.2)).trans
  apply Nat.mul_le_mul_left
  rw [card_port, scanBound]
  exact Nat.mul_le_mul (by omega) (Nat.succ_le_succ (network_length G U W t c.1 c.2))

end HasseJump.Frontier.Detour.Guide

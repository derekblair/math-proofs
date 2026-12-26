import MathProofs.Erdos151.RamseyRowCuts
import MathProofs.Erdos151.RamseyIsolatedCut

/-! Replace the (15,27) cuts by (16,32) and a restricted (14,22)
case. The other five windows keep the supporting lines in RamseyRowCuts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks

def stop52 (q : ℕ) : ℕ :=
  if q = 14 then 21 else if q = 15 then 27 else if q = 16 then 33 else cutMinimum q

theorem limit52 : ∀ d ≤ 6, 21-(d+1) < cutoff 5 →
    52 ≤ Cut52.limit d + stop52 (21-(d+1)) := by decide +kernel

/-- The special test only asks about a full graph with exactly one
degree-six vertex and a cut containing an isolated edge. -/
def FocusedCoverage (V : Type*) : Prop :=
  ∀ {G : SimpleGraph V} {Q : Finset V} {e : ℕ}, Thin G Q 6 →
    SixWindow Q.card e → mass G Q = 2*e → ∀ v ∈ Q, ∀ b : ℕ,
      Thin G (dual G Q v) 5 → mass G (dual G Q v) = 2*b →
      cutMinimum (dual G Q v).card ≤ b →
      (b < (if e = 52 then stop52 (dual G Q v).card else stopAt Q.card e (dual G Q v).card) ∨
        (e = 52 ∧ (dual G Q v).card = 14 ∧ b = 22 ∧
          (Cut52.high G Q).card = 1 ∧ IsolatedPair G (dual G Q v))) →
      ∃ g ∈ catalogue, ∃ f, Layout G Q g f

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Q : Finset V}

theorem FocusedCoverage.last (p : FocusedCoverage V) (h : Thin G Q 6)
    (n : Q.card = 21) (m : mass G Q = 104) :
    ∃ g ∈ catalogue, ∃ f, Layout G Q g f := by
  have window : SixWindow Q.card 52 := by rw [n]; exact .inr (.inr ⟨rfl,.inr (.inr rfl)⟩)
  by_contra absent
  have bound (v) (i : v ∈ Q) : rowsum G Q v ≤ Cut52.limit (neighborsIn G Q v).card := by
    obtain ⟨b,eq⟩ := mass_even G (dual G Q v)
    have small := h.away i
    have floor := cut_minimum small
    have lower : stop52 (dual G Q v).card ≤ b := by
      by_contra! lt
      exact absent (p h window m v i b small eq (by omega) (.inl (by simpa using lt)))
    have size : 21 - ((neighborsIn G Q v).card + 1) = (dual G Q v).card := by
      have := dual_size (G := G) i
      omega
    have line := limit52 _ (h.deg i) (size.symm ▸ (edge_bounds 5 (by decide) small).1)
    rw [size] at line
    have := h.mass_split i
    omega
  have narrow : Cut52.Narrow G Q := ⟨h,n,m,bound⟩
  obtain ⟨z,s,c,e,pair⟩ := narrow.isolated
  have small := h.away s
  have := cut_minimum small
  exact absent (p h window m z s 22 small e (by omega) (.inr ⟨rfl,c,rfl,narrow.numbers.2,pair⟩))

theorem FocusedCoverage.root (p : FocusedCoverage V) : RootCoverage V := by
  intro A T e h window m v i b small eq lb lt
  by_cases last : e = 52
  · have n : T.card = 21 := by unfold SixWindow at window; omega
    exact p.last h n (by omega)
  exact p h window m v i b small eq lb (.inl (by rw [if_neg last]; exact lt))

theorem FocusedCoverage.noSix (p : FocusedCoverage V) : NoSix V := p.root.noSix

end Erdos151.ActiveCuts.RowMasks

namespace Erdos151

theorem bound_from_focused_rows {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (p : ActiveCuts.RowMasks.FocusedCoverage V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_rooted_rows G hk n h p.root

end Erdos151

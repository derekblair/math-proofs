import MathProofs.Erdos151.RamseyRowCatalogue
import MathProofs.Erdos151.RamseySixteen

/-! Rooted form of the remaining coverage obligation. Above each
indicated half-open interval the supporting line rules out the
whole window by averaging. Empty intervals need no input. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks

def cutMinimum (q : ℕ) : ℕ := if q = 16 then 32 else edgeFloor 5 q

theorem cut_minimum {V : Type*} [Fintype V] {G : SimpleGraph V} {Q : Finset V}
    (h : Thin G Q 5) : 2 * cutMinimum Q.card ≤ mass G Q := by
  unfold cutMinimum
  split
  next n => exact h.sixteen n
  next => exact (edge_bounds 5 (by decide) h).2

/-- The first edge count outside the required tests at a cut of order q. -/
def stopAt (n e q : ℕ) : ℕ :=
  if q = 14 ∧ e ≠ 50 ∧ e ≠ 51 then 21
  else if q = 15 ∧ n ≥ 20 then
    if e = 52 then 28 else if e = 44 ∨ e = 51 then 27 else 26
  else cutMinimum q

/-- For a root of Q the smaller graph on its nonneighbors has cap
five. A completion in the range must match some listed full graph. -/
def RootCoverage (V : Type*) : Prop :=
  ∀ {G : SimpleGraph V} {Q : Finset V} {e : ℕ}, Thin G Q 6 →
    SixWindow Q.card e → mass G Q = 2*e → ∀ v ∈ Q, ∀ b : ℕ,
      Thin G (dual G Q v) 5 → mass G (dual G Q v) = 2*b →
      cutMinimum (dual G Q v).card ≤ b → b < stopAt Q.card e (dual G Q v).card →
      ∃ g ∈ catalogue, ∃ f, Layout G Q g f

theorem lines {n e : ℕ} (window : SixWindow n e) :
    ∃ a b : ℕ, (n-a)*(2*e) < n*b ∧ ∀ d ≤ 6, n-(d+1) < cutoff 5 →
      a*d+b ≤ 2 * stopAt n e (n-(d+1)) + 2*(d*d) := by
  rcases window with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩
  · exact ⟨6,50,by decide,by decide +kernel⟩
  · exact ⟨8,52,by decide,by decide +kernel⟩
  · exact ⟨6,62,by decide,by decide +kernel⟩
  · exact ⟨8,62,by decide,by decide +kernel⟩
  · exact ⟨8,64,by decide,by decide +kernel⟩
  exact ⟨9,60,by decide,by decide +kernel⟩

variable {V : Type*} [Fintype V]

theorem RootCoverage.covers (p : RootCoverage V) : Covers V catalogue := by
  intro G Q e h window m
  by_contra absent
  have low (v) (i : v ∈ Q) :
      2 * stopAt Q.card e (dual G Q v).card ≤ mass G (dual G Q v) := by
    obtain ⟨b,eq⟩ := mass_even G (dual G Q v)
    have small := h.away i
    have := cut_minimum small
    by_contra! lt
    exact absent (p h window m v i b small eq (by omega) (by omega))
  obtain ⟨a,b,score,line⟩ := lines window
  have high := h.raise_floor (e := e+1) (n := Q.card) rfl (stopAt Q.card e) low a b
    (by decide) (by rw [Nat.add_sub_cancel]; exact score) line
  omega

theorem RootCoverage.noSix (p : RootCoverage V) : NoSix V :=
  catalogue_noSix (RootCoverage.covers p)

end Erdos151.ActiveCuts.RowMasks

namespace Erdos151

theorem bound_from_rooted_rows {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (p : ActiveCuts.RowMasks.RootCoverage V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_six_rows G hk n h (ActiveCuts.RowMasks.RootCoverage.noSix p)

end Erdos151

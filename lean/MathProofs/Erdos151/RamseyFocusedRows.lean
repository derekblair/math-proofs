import MathProofs.Erdos151.RamseyRowCuts
import MathProofs.Erdos151.RamseyIsolatedCut

/-! Replace the (15,27) cuts by (16,32) and a restricted (14,22)
case. The other five windows keep the supporting lines in RamseyRowCuts. -/
noncomputable section
open Finset
namespace Erdos151.ActiveCuts.RowMasks

def stop52 (q : ℕ) : ℕ :=
  if q = 14 then 21 else if q = 15 then 27 else if q = 16 then 33 else cutMinimum q

theorem limit52 : ∀ d ≤ 6, 21-(d+1) < cutoff 5 →
    52 ≤ Cut52.limit d + stop52 (21-(d+1)) := by decide +kernel

/-- Full order, full edges, cut order and cut edges. -/
def ordinaryCuts : List (ℕ × ℕ × ℕ × ℕ) :=
  [(19,36,14,20),
   (20,43,14,20), (20,43,15,25),
   (20,44,14,20), (20,44,15,25), (20,44,15,26),
   (21,50,15,25),
   (21,51,15,25), (21,51,15,26),
   (21,52,14,20), (21,52,15,25), (21,52,15,26), (21,52,16,32)]

/-- Enumerate only the nonempty parts of the half-open cut intervals.
The focused and original stops use the same lower endpoint. -/
def checkIntervals (stop : ℕ → ℕ) (test : ℕ → ℕ → Bool) : Bool :=
  (List.range 18).all fun q =>
    (List.range (stop q - cutMinimum q)).all fun i => test q (cutMinimum q + i)

theorem checkIntervals_sound {stop : ℕ → ℕ} {test : ℕ → ℕ → Bool}
    (ok : checkIntervals stop test = true) {q b : ℕ}
    (hq : q < 18) (hi : b < stop q) (lo : cutMinimum q ≤ b) : test q b = true := by
  simp only [checkIntervals,List.all_eq_true,List.mem_range] at ok
  have hit := ok q hq (b - cutMinimum q) (by omega)
  rwa [show cutMinimum q + (b - cutMinimum q) = b by omega] at hit

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem ordinary_of_bounds {n e : ℕ} (window : SixWindow n e) :
    ∀ q < 18, ∀ b < (if e = 52 then stop52 q else stopAt n e q),
      cutMinimum q ≤ b → (n,e,q,b) ∈ ordinaryCuts := by
  have ok : checkIntervals (fun q => if e = 52 then stop52 q else stopAt n e q)
      (fun q b => decide ((n,e,q,b) ∈ ordinaryCuts)) = true := by
    rcases window with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩ <;> decide +kernel
  intro q hq b hi lo
  exact of_decide_eq_true (checkIntervals_sound ok hq hi lo)

open scoped Classical

/-- The special test only asks about a full graph with exactly one
degree-six vertex and a cut containing an isolated edge. -/
def FocusedCoverage (V : Type*) : Prop :=
  ∀ {G : SimpleGraph V} {Q : Finset V} {e : ℕ}, Thin G Q 6 →
    SixWindow Q.card e → mass G Q = 2*e → ∀ v ∈ Q, ∀ b : ℕ,
      Thin G (dual G Q v) 5 → mass G (dual G Q v) = 2*b →
      ((Q.card,e,(dual G Q v).card,b) ∈ ordinaryCuts ∨
        (e = 52 ∧ (dual G Q v).card = 14 ∧ b = 22 ∧
          (Cut52.high G Q).card = 1 ∧ IsolatedPair G (dual G Q v))) →
      ∃ g ∈ catalogue, ∃ f, Layout G Q g f

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Q : Finset V}

theorem FocusedCoverage.last (p : FocusedCoverage V) (h : Thin G Q 6)
    (n : Q.card = 21) (m : mass G Q = 104) :
    ∃ g ∈ catalogue, ∃ f, Layout G Q g f := by
  have window : SixWindow Q.card 52 := by simp [SixWindow,n]
  by_contra absent
  have bound (v) (i : v ∈ Q) : rowsum G Q v ≤ Cut52.limit (neighborsIn G Q v).card := by
    obtain ⟨b,eq⟩ := mass_even G (dual G Q v)
    have small := h.away i
    have floor := cut_minimum small
    have lower : stop52 (dual G Q v).card ≤ b := by
      by_contra! lt
      have entry := ordinary_of_bounds window _ (edge_bounds 5 (by decide) small).1 b
        (by rw [if_pos rfl]; exact lt) (by omega)
      exact absent (p h window m v i b small eq (.inl entry))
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
  exact absent (p h window m z s 22 small e (.inr ⟨rfl,c,rfl,narrow.numbers.2,pair⟩))

theorem FocusedCoverage.root (p : FocusedCoverage V) : RootCoverage V := by
  intro A T e h window m v i b small eq lb lt
  by_cases last : e = 52
  · have n : T.card = 21 := by unfold SixWindow at window; omega
    exact FocusedCoverage.last p h n (by omega)
  have entry := ordinary_of_bounds window _ (edge_bounds 5 (by decide) small).1 b
    (by rw [if_neg last]; exact lt) lb
  exact p h window m v i b small eq (.inl entry)

theorem FocusedCoverage.noSix (p : FocusedCoverage V) : NoSix V :=
  RootCoverage.noSix (V := V) (FocusedCoverage.root p)

end Erdos151.ActiveCuts.RowMasks

namespace Erdos151

theorem bound_from_focused_rows {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (p : ActiveCuts.RowMasks.FocusedCoverage V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_rooted_rows G hk n h (ActiveCuts.RowMasks.FocusedCoverage.root p)

end Erdos151

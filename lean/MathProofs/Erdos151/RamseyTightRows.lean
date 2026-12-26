import MathProofs.Erdos151.RamseyFocusedRows
import MathProofs.Erdos151.RamseyTightFloors
import MathProofs.Erdos151.RamseyTightImages

/-! Discharge all nine ordinary cases involving (14,20) or (15,25).
Two alternative coverage assumptions remain, with five and four cases. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks
namespace CutSearch

set_option maxRecDepth 65536
set_option maxHeartbeats 400000000

theorem empty44 : completions tight15 5 4 15 = [] := by decide +kernel
theorem empty51 : completions tight15 5 5 21 = [] := by decide +kernel
theorem empty52a : completions tight14 5 6 26 = [] := by decide +kernel
theorem empty52b : completions tight15 5 5 22 = [] := by decide +kernel

end CutSearch
open CutSearch
noncomputable section

def remainingCuts : List (ℕ × ℕ × ℕ × ℕ) :=
  [(20,44,15,26), (21,51,15,26), (21,52,15,26)]

def focusedRest := remainingCuts ++ [(21,52,16,32)]
def rootedRest := remainingCuts ++ [(21,52,15,27)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem split_root {n e : ℕ} (window : SixWindow n e) :
    ∀ q < 18, ∀ b < stopAt n e q, cutMinimum q ≤ b →
      (n,e,q,b) ∈ rootedRest ∨ ((n,e,q,b) ∈ ordinaryCuts ∧ (n,e,q,b) ∉ focusedRest) := by
  have ok : checkIntervals (stopAt n e)
      (fun q b => decide ((n,e,q,b) ∈ rootedRest ∨
        ((n,e,q,b) ∈ ordinaryCuts ∧ (n,e,q,b) ∉ focusedRest))) = true := by
    rcases window with ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩ <;> decide +kernel
  intro q hq b hi lo
  exact of_decide_eq_true (checkIntervals_sound ok hq hi lo)

open scoped Classical

/-- The three shared cases and the sixteen-vertex cut, plus the
isolated-edge condition already imposed by FocusedCoverage. -/
def FiveCases (V : Type*) : Prop :=
  ∀ {G : SimpleGraph V} {Q : Finset V} {e : ℕ}, Thin G Q 6 →
    SixWindow Q.card e → mass G Q = 2*e → ∀ v ∈ Q, ∀ b : ℕ,
      Thin G (dual G Q v) 5 → mass G (dual G Q v) = 2*b →
      ((Q.card,e,(dual G Q v).card,b) ∈ focusedRest ∨
        (e = 52 ∧ (dual G Q v).card = 14 ∧ b = 22 ∧
          (Cut52.high G Q).card = 1 ∧ IsolatedPair G (dual G Q v))) →
      ∃ g ∈ catalogue, ∃ f, Layout G Q g f

/-- The alternative retaining all 101 smaller graphs at (15,27). -/
def FourCases (V : Type*) : Prop :=
  ∀ {G : SimpleGraph V} {Q : Finset V} {e : ℕ}, Thin G Q 6 →
    SixWindow Q.card e → mass G Q = 2*e → ∀ v ∈ Q, ∀ b : ℕ,
      Thin G (dual G Q v) 5 → mass G (dual G Q v) = 2*b →
      (Q.card,e,(dual G Q v).card,b) ∈ rootedRest →
      ∃ g ∈ catalogue, ∃ f, Layout G Q g f

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Q : Finset V} {e b : ℕ} {v : V}

theorem tight_ordinary (h : Thin G Q 6) (m : mass G Q = 2*e)
    (i : v ∈ Q) (c : mass G (dual G Q v) = 2*b)
    (entry : (Q.card,e,(dual G Q v).card,b) ∈ ordinaryCuts)
    (out : (Q.card,e,(dual G Q v).card,b) ∉ focusedRest) :
    ∃ g ∈ catalogue, ∃ f, Layout G Q g f := by
  have := dual_size (G := G) i
  have sub := h.away i
  simp only [ordinaryCuts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at entry
  simp only [focusedRest,remainingCuts,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at out
  rcases entry with a|a|a|a|a|a|a|a|a|a|a|a|a
  · exact (no19 h a.1 (by omega) i a.2.2.1 (by omega)).elim
  · exact (no20a h a.1 (by omega) i a.2.2.1 (by omega)).elim
  · exact (no20b h a.1 (by omega) i a.2.2.1 (by omega)).elim
  · obtain ⟨f,r⟩ := layout14 sub a.2.2.1 (by omega)
    exact coversCuts_sound h i r step44 a.1 (by omega) (by omega)
  · exact (exclude_cut h i (layout15 sub a.2.2.1 (by omega)) empty44 (by omega) (by omega)).elim
  · exact (out (.inl a)).elim
  · exact (no21 h a.1 (by omega) i a.2.2.1 (by omega)).elim
  · exact (exclude_cut h i (layout15 sub a.2.2.1 (by omega)) empty51 (by omega) (by omega)).elim
  · exact (out (.inr (.inl a))).elim
  · exact (exclude_cut h i (layout14 sub a.2.2.1 (by omega)) empty52a (by omega) (by omega)).elim
  · exact (exclude_cut h i (layout15 sub a.2.2.1 (by omega)) empty52b (by omega) (by omega)).elim
  · exact (out (.inr (.inr (.inl a)))).elim
  exact (out (.inr (.inr (.inr a)))).elim

theorem FiveCases.focused (p : FiveCases V) : FocusedCoverage V := by
  intro A T e h window m v i b sub c entry
  rcases entry with ord|special
  · by_cases rest : (T.card,e,(dual A T v).card,b) ∈ focusedRest
    · exact p h window m v i b sub c (.inl rest)
    exact tight_ordinary h m i c ord rest
  exact p h window m v i b sub c (.inr special)

theorem FourCases.root (p : FourCases V) : RootCoverage V := by
  intro A T e h window m v i b sub c lo lt
  rcases split_root window _ (edge_bounds 5 (by decide) sub).1 b lt lo with rest|⟨ord,out⟩
  · exact p h window m v i b sub c rest
  exact tight_ordinary h m i c ord out

end
end Erdos151.ActiveCuts.RowMasks

namespace Erdos151
open ActiveCuts.RowMasks

theorem bound_from_remaining_cuts {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (p : FiveCases V ∨ FourCases V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_rooted_rows G hk n h (p.elim (fun a => FocusedCoverage.root (FiveCases.focused a)) FourCases.root)

end Erdos151

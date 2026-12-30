import MathProofs.HasseJump.ExpressionCoreHints

/-! # One total search with a checkable lower certificate

The empty split is tried at every rank. When its list at one below
the returned palette fits, every better presentation would have been
considered. This check uses the actual output, even after an improvement
by one of the supplied hints.
-/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Slots.Syntax
open Profiles (target width)
open Probe.Table (build build_le build_spec improved)
open Exterior (Fast Guided Tapes)
open LocalSupports (PresentsAt)

variable (d : Bool) (e : ℕ) (X : Poset → List ℕ) (H : Poset → Hints) (p : Poset)

def extras := guide p (combined d e X p) ++ partialGuide d e H p

def enhanced := build d (extras d e X H)

theorem enhanced_spec :
    width d p ≤ (enhanced d e X H p).1 ∧
    (enhanced d e X H p).1 ≤ (combined d e X p).1 ∧
    PresentsAt d p (enhanced d e X H p) (enhanced d e X H p).1 := by
  obtain ⟨lo,_,_,t,ok,_,eq,_⟩ := build_spec d (extras d e X H) p
  obtain ⟨u,g,v⟩ := guide_ok (combined_spec d e X p).2.2
  refine ⟨lo,build_le (D := extras d e X H) ?_,t,ok,eq⟩
  exact ⟨u,g.mono (fun _ a => List.mem_append_left _ a),v⟩

theorem enhanced_le {j : ℕ} (close : CoversTerm d e p (H p) j) : (enhanced d e X H p).1 ≤ j := by
  obtain ⟨u,g,v⟩ := hinted d e (H := H) close
  apply build_le (D := extras d e X H)
  exact ⟨u,g.mono (fun _ a => List.mem_append_right _ a),v⟩

theorem compete :
    (enhanced d e X H p).1 ≤ (improved d p).1 :=
  ((enhanced_spec d e X H p).2.1.trans (dominates d e X p)).trans
    (LocalSupports.adaptive_spec d e p).2.1

theorem small_exact (h : (enhanced d e X H p).1 ≤ 3) :
    (enhanced d e X H p).1 = width d p := by
  apply le_antisymm _ (enhanced_spec d e X H p).1
  by_cases small : width d p ≤ 2
  · exact (compete d e X H p).trans_eq (Probe.Table.improved_exact d p (.inl small))
  omega

theorem rank_exact (few : mass p (width d p) ≤ allowance d e p) :
    (enhanced d e X H p).1 = width d p := by
  obtain ⟨u,ok,_⟩ := (Profiles.original_spec d p).2.2
  apply le_antisymm _ (enhanced_spec d e X H p).1
  exact enhanced_le d e X H p ⟨u,ok,(low ok).mono fun _ m =>
    no_hint ((mass_mono p m).trans few)⟩

theorem below_exact (few : mass p ((enhanced d e X H p).1-1) ≤ allowance d e p) :
    (enhanced d e X H p).1 = width d p := by
  by_cases le : (enhanced d e X H p).1 ≤ width d p
  · exact le_antisymm le (enhanced_spec d e X H p).1
  exact rank_exact d e X H p ((mass_mono p (by omega)).trans few)

theorem enhanced_exact (h : ExactCase d e X p ∨ CoversTerm d e p (H p) (width d p) ∨
    mass p ((enhanced d e X H p).1-1) ≤ allowance d e p) :
    (enhanced d e X H p).1 = width d p := by
  obtain ⟨lo,hi,_⟩ := enhanced_spec d e X H p
  rcases h with old | hint | few
  · exact le_antisymm (hi.trans_eq (combined_exact d e X p old)) lo
  · exact le_antisymm (enhanced_le d e X H p hint) lo
  exact below_exact d e X H p few

def cert (q : Poset) (b : ℕ) (s : Source) :=
  decide (s.1 ≤ 3) || decide (0 < (bank q (s.1-1) b).length)

def inspect : Bool × Source :=
  (cert p (allowance d e p) (enhanced d e X H p),enhanced d e X H p)

theorem inspect_iff :
    (inspect d e X H p).1 = true ↔
      (enhanced d e X H p).1 ≤ 3 ∨ mass p ((enhanced d e X H p).1-1) ≤ allowance d e p := by
  simp only [inspect,cert,Bool.or_eq_true,decide_eq_true_eq]
  rcases bank_spec p ((enhanced d e X H p).1-1) (positive d e p) with
    ⟨eq,le,_⟩ | ⟨empty,big⟩
  · rw [eq]
    exact or_congr Iff.rfl (iff_of_true (mass_positive _ _) le)
  simp [empty,big.not_ge]

theorem inspect_sound : Sound d (inspect d e X H) := by
  intro q hit
  have eq := ((inspect_iff d e X H q).mp hit).elim
    (small_exact d e X H q) (below_exact d e X H q)
  have pres := (enhanced_spec d e X H q).2.2
  rw [eq] at pres
  exact pres

variable {M : CostModel}

theorem enhanced_time (x : Fast M d (fun _ => True) X) (h : Fast M d (fun _ => True) H) :
    Fast M d (fun _ => True) (enhanced d e X H) := by
  have f : PTS M orderOf := PTS.snd.snd'.comp Exterior.pts_leaves
  have earlier := ((combined_time d e X x).post f).intervals
  exact Probe.Table.build_time (D := extras d e X H)
    (append_fast d earlier (partial_time d e h))

theorem inspect_time (x : Fast M d (fun _ => True) X) (h : Fast M d (fun _ => True) H) :
    Fast M d (fun _ => True) (inspect d e X H) := by
  have bit : PTS M fun q : Poset × ℕ × Source => cert q.1 q.2.1 q.2.2 :=
    (PTS.le' PTS.snd.snd'.fst' (PTS.const 3)).or' (PTS.lt' (PTS.const 0) (PTS.length'
      (pts_enumerate PTS.fst (PTS.snd.snd'.fst'.sub (PTS.const 1)) PTS.snd.fst'
        (PTS.const ([],[])))))
  have result := enhanced_time d e X H x h
  exact ((Exterior.fast_input M d (fun _ => True)).pair
    ((allowance_time d e M).pair result)).post (bit.pair PTS.snd.snd')

end HasseJump.Clique.Search.Cores.Traces

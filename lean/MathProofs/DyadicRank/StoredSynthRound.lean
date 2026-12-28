import MathProofs.DyadicRank.StoredSynthDepth
import MathProofs.DyadicRank.StoredSynthTable

/-! The compiler of Section 382 gives exactly k+2 instructions
on k+1 scratch registers. Restrict the search to this relation,
but allow any simple code meeting it. -/
namespace DyadicRank.StoredSynth
open StoredJet (Program)
open Tape.Ram (SimpleCode)
variable {n p q : ℕ} {P : Program n p}

def Valid (t : Table n p q) (P : Program n p) :=
  accepts t P = true ∧ SimpleCode P.code ∧ P.code.length = P.k+2

def round (t : Table n p q) (k : ℕ) : Trial (Program n p) :=
  let w := words (alphabet n p k) (k+2) (fun c => accepts t ⟨k,c⟩)
  (w.1.map (fun c => ⟨k,c⟩),w.2)

theorem round_some (t : Table n p q) (k : ℕ) (h : (round t k).1 = some P) :
    Valid t P ∧ P.k = k := by
  simp only [round,Option.map_eq_some_iff] at h
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨hl,hs,he⟩ := words_some _ _ _ hc
  exact ⟨⟨he,fun i hi => (alphabet_mem i).mp (hs i hi),hl⟩,rfl⟩

theorem round_hit (t : Table n p q) (h : Valid t P) : (round t P.k).1 ≠ none := by
  intro he
  simp only [round,Option.map_eq_none_iff] at he
  exact words_none _ _ _ he h.2.2 (fun i hi => (alphabet_mem i).mpr (h.2.1 i hi)) h.1

def capacity (s k : ℕ) := (radix s k)^(k+2)

theorem round_bound (t : Table n p q) (k : ℕ) :
    (round t k).2 ≤ capacity ((2+p)*n) k := by
  unfold capacity
  rw [← alphabet_length]
  exact words_bound _ _ (fun c => accepts t ⟨k,c⟩)

end DyadicRank.StoredSynth

import MathProofs.DyadicRank.StoredWalkPort
import MathProofs.DyadicRank.StoredBitStreamValid
import Mathlib.Data.ZMod.Basic

/-! Initialize the input pairs in order. Slot zero stays reserved for
the end of the predecessor chain. -/
noncomputable section
namespace DyadicRank.StoredWalk
open StoredBit
variable {p n : ℕ} {K : Type}

def initial (v : ℕ → K) : ℕ → Stream.Code K
  | 0 => []
  | r + 1 => .leaf 0 (v (1+2*r)) :: initial v r

theorem initial_cursor (v : ℕ → K) (r : ℕ) :
    Stream.cursor (initial v r) = 1+2*r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [initial, Stream.cursor, Stream.dst, ih]; omega

theorem initial_legal (v : ℕ → K) (r : ℕ) : Stream.legal (initial v r) := by
  induction r with
  | zero => trivial
  | succ r ih => exact ih

theorem initial_spec [CommRing K] (v : ℕ → K) (r : ℕ) {j : ℕ}
    (hj : input (1+2*r) j) :
    j ∈ Stream.leaves (initial v r) ∧ Stream.values (initial v r) j = v j := by
  unfold input at hj
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : j = 1+2*r
    · simp [initial, Stream.leaves, initial_cursor, h, Stream.values, Stream.dst, Stream.eval]
    obtain ⟨hl,hv⟩ := ih (by omega)
    exact ⟨Finset.mem_insert_of_mem hl, (Stream.old_value (Stream.leaves_live hl) _).trans hv⟩

def slots (p n : ℕ) := 2 + (p+2)*n

theorem slots_eq (p n : ℕ) : 1+2*slots p n = base p n := by unfold slots base; omega

def seedFile (q : ℕ) (w : Site p n → ℤ) :=
  initial (fun j => (scalar w j : ZMod q)) (slots p n)

theorem seed_spec (q : ℕ) (w : Site p n → ℤ) (i : Site p n) {j : ℕ}
    (hj : input (base p n) j) :
    let t := seedFile q w
    let a := load (Jet.mark w i) j
    j ∈ Stream.leaves t ∧ Stream.values t j = (a.1 : ZMod q) ∧
      Stream.mark (port i) t j = (a.2 : ZMod q) := by
  have h := initial_spec (fun k => (scalar w k : ZMod q)) (slots p n)
    (j := j) (by rwa [slots_eq])
  refine ⟨h.1, ?_, ?_⟩
  · rw [load_mark w i hj]
    exact h.2
  · unfold seedFile
    rw [Stream.initial _ h.1, load_mark w i hj, h.2]
    split <;> simp

end DyadicRank.StoredWalk

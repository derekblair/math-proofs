import MathProofs.HasseJump.BagFold
import MathProofs.HasseJump.BagSignal

/-! # One postorder scan per vertex

The shape test is separate, so it still runs on an empty graph. Once
the shape is known, a vertex scan ends with exactly one summary.
-/

namespace HasseJump.Frontier.BagTree

def leafAt (i : ℕ) (b : List ℕ) : Signal := tipSignal (decide (i ∈ b))

def forkAt (i : ℕ) (b : List ℕ) : Signal → Signal → Signal :=
  joinSignal (decide (i ∈ b))

def scan (i : ℕ) (w : Tape) : Stack Signal :=
  reduceTape (leafAt i) (forkAt i) (tipSignal false) w

def shapeBit (w : Tape) : Bool := singleRoot (scan 0 w)

theorem shapeBit_iff (w : Tape) : shapeBit w = true ↔ ∃ T, w = write id T :=
  singleRoot_iff (leafAt 0) (forkAt 0) (tipSignal false) w

def allConnected (n : ℕ) (w : Tape) : Bool :=
  (List.range n).all fun i => connected ((scan i w).2.getD 0 (tipSignal false))

variable {n : ℕ}

private theorem contains_val (x : Fin n) (b : List (Fin n)) :
    decide (x.val ∈ b.map Fin.val) = decide (x ∈ b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.mem_map,Fin.val_inj,exists_eq_right]

private theorem summarize_number (x : Fin n) (T : BagTree (Fin n)) :
    summarize (leafAt x.val) (forkAt x.val) (number Fin.val T) = signal x T := by
  induction T with
  | tip b => rw [number,summarize,leafAt,contains_val,signal]
  | fork b l r il ir => rw [number,summarize,forkAt,contains_val,il,ir,signal]

theorem scan_write (x : Fin n) (T : BagTree (Fin n)) :
    scan x.val (write Fin.val T) = (true,[signal x T]) := by
  rw [scan,reduceTape_write,summarize_number]

theorem allConnected_iff (T : BagTree (Fin n)) :
    allConnected n (write Fin.val T) = true ↔ ∀ x, ∃ p, Home T x p := by
  have eq (x : Fin n) :
      connected ((scan x.val (write Fin.val T)).2.getD 0 (tipSignal false)) = true ↔
        ∃ p, Home T x p := by
    rw [scan_write]
    exact connected_iff x T
  simp only [allConnected,List.all_eq_true,List.mem_range]
  exact ⟨fun h x => (eq x).mp (h x.val x.isLt),
    fun h i hi => (eq ⟨i,hi⟩).mpr (h ⟨i,hi⟩)⟩

end HasseJump.Frontier.BagTree

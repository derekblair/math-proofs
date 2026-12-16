import MathProofs.PolyspacePoset.UnaryMove

/-! Halving by paired pops. An unmatched last symbol causes
a test and a no-op. The carry stack is empty again at return. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

def halveBody (i j : ℕ) := Prog.seq (actAt i .down)
  (.cond (positive i) (.seq (actAt i .down) (actAt j .up)) skip)

def pairsOf (i j : ℕ) := Prog.loop (positive i) (halveBody i j)
def halve (i j : ℕ) := Prog.seq (pairsOf i j) (moveTo j i true)

theorem pair_run (tape : Strip) (s : Reg) (z : Source) {i j : ℕ} (h : i ≠ j) (v a : ℕ) :
    Runs (pairsOf i j) (layout tape (write (write s j a) i v) z)
      (layout tape (write (write s j (a+v/2)) i 0) z) (5*v+1) := by
  induction v using Nat.strong_induction_on generalizing a with
  | h v ih =>
    cases v with
    | zero =>
      exact Runs.exitLoop (by rw [positive_eval,read_now]; rfl)
    | succ v =>
      have d := act_run tape (write (write s j a) i (v+1)) z i .down
      rw [read_now,Delta.act,Nat.add_sub_cancel,overwrite] at d
      have test : (positive i).eval (layout tape (write (write s j a) i (v+1)) z) = true := by
        rw [positive_eval,read_now]; simp
      cases v with
      | zero =>
        have off : (positive i).eval (layout tape (write (write s j a) i 0) z) = false := by
          rw [positive_eval,read_now]; rfl
        exact (Runs.again test (Runs.seq d (Runs.no off (skip_run _)))
          (Runs.exitLoop off)).more (by decide)
      | succ v =>
        have on : (positive i).eval (layout tape (write (write s j a) i (v+1)) z) = true := by
          rw [positive_eval,read_now]; simp
        have e := act_run tape (write (write s j a) i (v+1)) z i .down
        rw [read_now,Delta.act,Nat.add_sub_cancel,overwrite] at e
        have u := act_run tape (write (write s j a) i v) z j .up
        rw [read_other h.symm,read_now,Delta.act,commute _ _ _ h,overwrite] at u
        have r := ih v (by omega) (a+1)
        rw [show a+1+v/2 = a+(v+1+1)/2 by omega] at r
        exact (Runs.again test (Runs.seq d (Runs.yes on (Runs.seq e u))) r).more (by omega)

theorem halve_run (tape : Strip) (s : Reg) (z : Source) {i j : ℕ} (h : i ≠ j) (a : s j = 0) :
    Runs (halve i j) (layout tape s z) (layout tape (write s i (s i/2)) z) (8*s i+2) := by
  have r := pair_run tape s z h (s i) 0
  rw [same s j _ a,same s i _ rfl,zero_add] at r
  have w := move_to_run tape (write (write s j (s i/2)) i 0) z h.symm true
  rw [read_other h.symm,read_now,read_now,commute _ 0 0 h,overwrite,overwrite,same s j _ a,
    show alter true 0 (s i/2) = s i/2 from Nat.zero_add _] at w
  exact (Runs.seq r w).more (by omega)

def halves : ℕ → ℕ → ℕ
  | 0,x => x
  | i+1,x => halves i (x/2)

theorem halves_le (i x : ℕ) : halves i x ≤ x := by
  induction i generalizing x with
  | zero => exact le_rfl
  | succ i ih => exact (ih (x/2)).trans (by omega)

end PolyspacePoset.Store.Physical.Builder

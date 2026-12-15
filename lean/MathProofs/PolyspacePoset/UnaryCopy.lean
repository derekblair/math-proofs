import MathProofs.PolyspacePoset.UnaryMove

/-! A read-only variable is copied by saving its value on a
temporary stack during the destructive pass, then restoring it. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

def save (i b : ℕ) := Prog.loop (positive i)
  (step fun j => if j = i then .down else if j = b ∨ j = b+1 then .up else .idle)

def duplicate (i b : ℕ) := Prog.seq (save i b) (moveTo (b+1) i true)

theorem save_run (tape : Strip) (s : Reg) (z : Source) {i b : ℕ} (h : i < b)
    (hb : s b = 0) (hc : s (b+1) = 0) :
    Runs (save i b) (layout tape s z)
      (layout tape (write (write (write s i 0) b (s i)) (b+1) (s i)) z) (s i*(1+1)+1) := by
  let f := fun k => write (write (write s i k) b (s i-k)) (b+1) (s i-k)
  have a : f (s i) = s := by
    simp only [f,Nat.sub_self,same s i _ rfl,same s b 0 hb,same s (b+1) 0 hc]
  have e : f 0 = write (write (write s i 0) b (s i)) (b+1) (s i) := by simp [f]
  suffices r : Runs (save i b) (layout tape (f (s i)) z) (layout tape (f 0) z)
      (s i*(1+1)+1) by rwa [a,e] at r
  have ib : i ≠ b := by omega
  have ic : i ≠ b+1 := by omega
  apply count_run (z := fun _ => z) (i := i) f
  · simp [f,ib,ic]
  intro k hk
  refine ⟨by simp [f,ib,ic],?_⟩
  apply step_run
  intro j
  by_cases a : j = i
  · subst j; simp [f,ib,ic,Delta.act]
  by_cases e : j = b
  · subst j; simp [f,a,Delta.act]; omega
  by_cases g : j = b+1
  · subst j; simp [f,a,Delta.act]; omega
  simp [f,a,e,g,Delta.act]

theorem duplicate_run (tape : Strip) (s : Reg) (z : Source) {i b : ℕ} (h : i < b)
    (hb : s b = 0) (hc : s (b+1) = 0) :
    Runs (duplicate i b) (layout tape s z) (layout tape (write s b (s i)) z) (5*s i+2) := by
  have ic : i ≠ b+1 := by omega
  have ib : i ≠ b := by omega
  have r := Runs.seq (save_run tape s z h hb hc)
    (move_to_run tape _ _ ic.symm true)
  have e : write (write (write (write s i 0) b (s i)) (b+1) 0) i (s i) =
      write s b (s i) := by
    funext j
    by_cases a : j = i
    · subst j; simp [ib]
    by_cases d : j = b+1
    · subst j; simp [a,hc]
    simp [write,d,a]
  simp only [read_now,read_other ic,read_other ib,alter,ite_true,zero_add,overwrite,e] at r
  exact r.more (by omega)

end PolyspacePoset.Store.Physical.Builder

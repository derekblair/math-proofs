import MathProofs.PolyspacePoset.UnaryLayout

/-! Destructive addition and truncated subtraction. The loop
counts individual unary symbols and erases its source. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

def actAt (i : ℕ) (d : Delta) := step fun j => if j = i then d else .idle

theorem act_run (tape : Strip) (s : Reg) (z : Source) (i : ℕ) (d : Delta) :
    Runs (actAt i d) (layout tape s z) (layout tape (write s i (d.act (s i))) z) 1 := by
  apply step_run
  intro j
  by_cases h : j = i
  · subst j; simp
  · rw [ite_eq_right h,read_other h]; rfl

def alter (up : Bool) (v n : ℕ) := if up then v+n else v-n
def sign (up : Bool) : Delta := if up then .up else .down

def moveTo (i j : ℕ) (up : Bool) := Prog.loop (positive i)
  (.seq (actAt i .down) (actAt j (sign up)))

theorem move_to_run (tape : Strip) (s : Reg) (z : Source) {i j : ℕ} (h : i ≠ j) (up : Bool) :
    Runs (moveTo i j up) (layout tape s z)
      (layout tape (write (write s i 0) j (alter up (s j) (s i))) z) (s i*(1+(1+1))+1) := by
  let f := fun k => write (write s i k) j (alter up (s j) (s i-k))
  have a : f (s i) = s := by
    simp only [f,Nat.sub_self,alter,Nat.add_zero,Nat.sub_zero,ite_self,same s i _ rfl,same s j _ rfl]
  have b : f 0 = write (write s i 0) j (alter up (s j) (s i)) := by simp [f]
  suffices r : Runs (moveTo i j up) (layout tape (f (s i)) z) (layout tape (f 0) z)
      (s i*(1+(1+1))+1) by rwa [a,b] at r
  apply count_run (z := fun _ => z) (i := i) f
  · simp [f,h]
  intro k hk
  refine ⟨by simp [f,h],?_⟩
  have r := Runs.seq (act_run tape (f (k+1)) z i .down)
    (act_run tape _ _ j (sign up))
  have e : (sign up).act (alter up (s j) (s i-(k+1))) = alter up (s j) (s i-k) := by
    cases up <;> simp [sign,Delta.act,alter] <;> omega
  simp only [f,read_other h,read_now,show Delta.down.act (k+1) = k from Nat.add_sub_cancel k 1,read_other h.symm,
    e,commute _ (i := j) (j := i) _ _ h.symm,overwrite] at r
  exact r

def erase (i : ℕ) := Prog.loop (positive i) (actAt i .down)

theorem erase_run (tape : Strip) (s : Reg) (z : Source) (i : ℕ) :
    Runs (erase i) (layout tape s z) (layout tape (write s i 0) z) (s i*(1+1)+1) := by
  suffices r : Runs (erase i) (layout tape (write s i (s i)) z)
      (layout tape (write s i 0) z) (s i*(1+1)+1) by rwa [same s i _ rfl] at r
  apply count_run (z := fun _ => z) (i := i) (write s i)
  · simp
  intro k _
  refine ⟨by simp,?_⟩
  simpa only [read_now,Delta.act,Nat.add_sub_cancel,overwrite] using
    act_run tape (write s i (k+1)) z i .down

end PolyspacePoset.Store.Physical.Builder

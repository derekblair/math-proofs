import URMPostorderGraphDuel

/-!
Use the full payload width as a signed word. Measure the first
operand in unary and turn it back, dropping one mark for the sign.
No input clock or knowledge of either word length is needed.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Measure
open Trial (Word)
variable {R : Nat}

inductive State where
  | count (x y a : Word) (k : Nat)
  | turn (a y x : Word) (k : Nat)
  | play (d : Duel.State)
  deriving DecidableEq, Repr

def step : State → Option State
  | .count (b::x) y a k => some (.count x y (b::a) (k+1))
  | .count [] y a (k+1) => some (.turn a y [] k)
  | .turn (b::a) y x k => some (.turn a y (b::x) k)
  | .turn [] y x k => some (.play (Duel.start k x y))
  | .play d => (Duel.step d).map .play
  | _ => none

def cells : State → Nat
  | .count x y a k | .turn a y x k => 4+x.length+y.length+a.length+k
  | .play d => 1+Duel.cells d

def start (x y : Word) := State.count x y [] 0
def finish (z : Word) := State.play (.done z)
def time (R : Nat) := 4*R+4
def space (R : Nat) := 4+3*R

private theorem count (x y a : Word) (k : Nat) (hx : x.length+k = R+1)
    (len : x.length+a.length = R+1) (hy : y.length = R+1) :
    Span step cells (space (R+1)) (.count x y a k) (x.length+1)
      (.turn (x.reverse++a) y [] R) := by
  have bound : cells (.count x y a k) ≤ space (R+1) := by simp only [cells,space]; omega
  induction x generalizing k a with
  | nil =>
    simp only [List.length_nil,Nat.zero_add] at hx len
    subst k
    exact .next bound rfl (.stop (by simp [cells,space,hy,len]; omega))
  | cons b x ih =>
    simp only [List.length_cons] at hx len
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next bound rfl (ih (b::a) (k+1) (by omega) (by simp only [List.length_cons]; omega)
      (by simp only [cells,space,List.length_cons]; omega))

private theorem turn (a y x : Word) (len : a.length+x.length = R+1) (hy : y.length = R+1) :
    Span step cells (space (R+1)) (.turn a y x R) (a.length+1)
      (.play (Duel.start R (a.reverse++x) y)) := by
  induction a generalizing x with
  | nil =>
    exact .next (by simp only [cells,space,List.length_nil] at *; omega) rfl
      (.stop (by simp only [cells,Duel.cells,Duel.start,space,List.length_nil] at *; omega))
  | cons b a ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    simp only [List.length_cons] at len
    exact .next (by simp only [cells,space,List.length_cons]; omega) rfl
      (ih _ (by simp only [List.length_cons]; omega))

theorem word_eq (x : Word) (h : x.length = R) : ∃ v : BitVec R, Bitmap.pad R v = x := by
  subst R
  refine ⟨BitVec.ofBoolListLE x,?_⟩
  rw [Bitmap.pad,Bitmap.inverse,Nat.sub_self,List.replicate_zero,List.append_nil]

theorem pass (x y : Word) (pos : 0 < R) (hx : x.length = R) (hy : y.length = R) :
    Span step cells (space R) (start x y) (time R)
      (finish (Bitmap.compete R R x y)) := by
  cases R with
  | zero => contradiction
  | succ n =>
    have a := count x y [] 0 (by omega : x.length+0 = n+1) (by simp [hx]) hy
    have b := turn x.reverse y [] (by simp [hx] : x.reverse.length+([] : Word).length = n+1) hy
    simp only [List.length_reverse,List.reverse_reverse,List.append_nil,hx] at a b
    have c : Span Duel.step Duel.cells (Duel.space n (n+1)) (Duel.start n x y)
        (Duel.time (n+1)) (.done (Bitmap.compete (n+1) (n+1) x y)) := by
      obtain ⟨v,rfl⟩ := word_eq x hx
      obtain ⟨w,rfl⟩ := word_eq y hy
      exact Duel.pass v w (Nat.le_refl _)
    have d := c.lift (g := step) (space := cells) (limit := space (n+1)) State.play
      (by intro v h; simp only [cells,space,Duel.space] at *; omega)
      (by intro u v e; simp only [step,e,Option.map_some])
    rw [show time (n+1) = (n+1+1)+(n+1+1)+Duel.time (n+1) by unfold time Duel.time; omega]
    exact (a.append b).append d

end URMBitRun.Graph.Measure

#print axioms URMBitRun.Graph.Measure.step
#print axioms URMBitRun.Graph.Measure.word_eq
#print axioms URMBitRun.Graph.Measure.pass

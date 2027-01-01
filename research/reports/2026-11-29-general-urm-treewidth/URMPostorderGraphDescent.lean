import URMPostorderGraphTraversal

/-!
Uniform per-node allowances and a local expansion inside the traversal.
Only the analysis uses maxima, over dictionary lengths up to the input
length. The time envelope uses all terminal assignments at that guess.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Descent
open URMSeparator
open Agenda Traversal
open Reply (ids)
open Frame (item)
variable {p w d k : Nat} {U : List (BitVec p)}

def context (es : List (Row p w)) (k : Nat) : Context :=
  ⟨k,p,es.length,Weave.endpoints es⟩

def peak (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (peak f n) (f (n+1))

private theorem bound {i n : Nat} (f : Nat → Nat) (le : i ≤ n) : f i ≤ peak f n := by
  induction n with
  | zero => rw [show i = 0 by omega,peak]; exact Nat.le_refl _
  | succ n ih =>
    rw [peak]
    by_cases h : i = n+1
    · subst i; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

def room (p m d k : Nat) := peak (fun i => Expand.space p m i k) d+5
def unitTime (p m d k : Nat) :=
  peak (fun i => Expand.time p m i k (3^(3*k+1))) d+2*room p m d k

private theorem work (es : List (Row p w)) (k : Nat) (small : U.length ≤ d) :
    Expand.time p es.length U.length k (Expand.trials es U k) ≤
      peak (fun i => Expand.time p es.length i k (3^(3*k+1))) d := by
  apply Nat.le_trans _ (bound _ small)
  have le : Expand.trials es U k ≤ 3^(3*k+1) := by
    unfold Expand.trials
    split
    · exact Nat.zero_le _
    · rename_i h
      have b := TerminalSearch.trials (Build.graph names es) (ids U) ((ids U).take (3*k+1)) k
      rw [List.length_take,ids,List.length_map,Nat.min_eq_left (by omega)] at b
      exact b
  have m := Nat.mul_le_mul_right (Attempt.time p es.length U.length k+1) le
  simp only [Expand.time,Expand.localTime,Separate.time,Schedule.time]
  split <;> omega

/-- Enough room to queue the right child, emit the bag and pay for
the later resumption, even when one or more names have width zero. -/
def Enough (S : Nat) (U : List (BitVec p)) : Expand.Reply → Prop
  | .leaf => (item U).size+1 ≤ S
  | .failed => True
  | .fork a => (Frame.take a.bag).size+(Frame.take a.right).size+2 ≤ S

theorem enter (es : List (Row p w)) (k : Nat) (m : Memory)
    (nd : (ids U).Nodup) (small : U.length ≤ d) :
    let S := room p es.length d k
    let T := unitTime p es.length d k
    ∃ o, Enter S T (context es k) m (item U) o ∧ Enough S U o ∧ Expand.Correct es U k o := by
  let B := Expand.space p es.length U.length k
  let S := room p es.length d k
  let T := unitTime p es.length d k
  let c := context es k
  have space : B+5 ≤ S := Nat.add_le_add_right (bound (fun i => Expand.space p es.length i k) small) _
  obtain ⟨n,o,l,r,h,ok⟩ := Expand.pass es nd k
  have pre := r.embed (g := step) (Q := Fits (c.size+m.size+S+2)) (State.call m)
    (fun _ a => ⟨B,by omega,a⟩) (by intro x y e; simp only [step,e])
  obtain ⟨j,b,tail⟩ := route c m (item U) o (B := B) h
  have run := pre.append (widen (b := c.size+m.size+S+2) tail (by omega))
  have cost : n+j+S ≤ T := by
    have u := Nat.le_trans l (work es k small)
    unfold T unitTime
    unfold S B at *
    omega
  refine ⟨o,⟨_,cost,run⟩,?_,ok⟩
  change Expand.Fits B _ at h
  cases o <;> simp only [Enough,Expand.Fits,Expand.Reply.cells,Frame.take,
    Frame.Item.size,item,Scatter.Bank.cells,Scatter.File.cells,Preparation.file,
    Preparation.File.cells] at h ⊢ <;> first | trivial | omega

end URMBitRun.Graph.Descent

#print axioms URMBitRun.Graph.Descent.room
#print axioms URMBitRun.Graph.Descent.unitTime
#print axioms URMBitRun.Graph.Descent.enter

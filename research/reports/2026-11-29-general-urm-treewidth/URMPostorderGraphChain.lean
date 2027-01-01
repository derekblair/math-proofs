import URMPostorderGraphTrim

/-!
One mask block. The last index is processed first. The counter
moves out and back for each selected occurrence. A join above the
whole chain must wait until the first occurrence has been emitted.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Trim
open URMSeparator
open Trial (Word)

def hits (i : Nat) : Word → List Nat
  | [] => []
  | b::xs => if b then i :: hits (i+1) xs else hits (i+1) xs

def chain (i : Nat) (xs : Word) := Shape.chain (hits i xs)

def work (i : Nat) : Word → Nat
  | [] => 0
  | b::xs => work (i+1) xs + (if b then 2*i+3 else 1)

def toll (q : Shape Nat) := 2*(q.rows.sum+q.rows.length)

theorem toll_branch (x y : Shape Nat) :
    toll (Shape.branch x y) = toll x+toll y := by
  rw [toll,toll,toll,Shape.branch_rows,List.sum_append_nat,List.length_append]; omega

theorem priced (i : Nat) (xs : Word) : work i xs = xs.length+toll (chain i xs) := by
  simp only [toll,chain,Shape.chain_rows]
  induction xs generalizing i with
  | nil => rfl
  | cons b xs ih =>
    rw [work,ih,hits,List.length_cons]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.sum_cons,List.length_cons] <;>
      omega

theorem scan (xs : Word) (i : Nat) (t : Mask.Tape) (f : Word) (o : File) :
    Run step ⟨.scan false [],(xs.map Mask.Symbol.row).reverse++t,f,o,false⟩ xs.length
      ⟨.scan (live (chain i xs)) xs,t,f,o,false⟩ := by
  induction xs generalizing i t with
  | nil => exact .nil _
  | cons b xs ih =>
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    refine (ih (i+1) _).append (.one ?_)
    cases b <;> simp only [step,chain,hits,Bool.false_eq_true,ite_false,ite_true,Shape.chain,
      live_branch,show live (.edge i) = true from rfl,Bool.false_or,Bool.true_or]

private theorem turn (u v : Word) (k : Nat) (t : Mask.Tape) (f : Word) (o : File) (z : Bool) :
    Run step ⟨.turn u v k,t,f,o,z⟩ (u.length+1)
      ⟨.emit (u.reverse++v) (k+u.length) false,t,f,o,z⟩ := by
  induction u generalizing v k with
  | nil => exact .one rfl
  | cons b u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show k+(u.length+1) = k+1+u.length by omega]
    exact .next rfl (ih _ _)

private theorem ticks (v : Word) (k j : Nat) (a : Bool) (t : Mask.Tape) (f : Word)
    (o : File) (z : Bool) :
    Run step ⟨.ticks v k j a,t,f,o,z⟩ (k+1)
      ⟨.back v 0 (j+k) a,t,f,List.replicate k (some true)++o,z⟩ := by
  induction k generalizing j o with
  | zero => exact .one rfl
  | succ k ih =>
    rw [List.replicate_succ',List.append_assoc,List.singleton_append,
      show j+(k+1) = j+1+k by omega]
    exact .next rfl (ih _ _)

private theorem back (v : Word) (k j : Nat) (a : Bool) (t : Mask.Tape) (f : Word)
    (o : File) (z : Bool) :
    Run step ⟨.back v k j a,t,f,o,z⟩ (j+1)
      ⟨.emit v (k+j) true,t,f,link true a o,z⟩ := by
  induction j generalizing k with
  | zero => exact .one rfl
  | succ j ih =>
    rw [show k+(j+1) = k+1+j by omega]
    exact .next rfl (ih _)

private theorem hit (v : Word) (i : Nat) (q : Shape Nat) (t : Mask.Tape) (f : Word)
    (o : File) (z : Bool) :
    Run step ⟨.emit (true::v) (i+1) (live q),t,f,code q++o,z⟩ (2*i+3)
      ⟨.emit v i true,t,f,code (Shape.branch (.edge i) q)++o,z⟩ := by
  have a := ticks v i 0 (live q) t f (some false::(code q++o)) z
  rw [Nat.zero_add] at a
  have b := back v 0 i (live q) t f (List.replicate i (some true)++some false::(code q++o)) z
  rw [Nat.zero_add] at b
  rw [code_branch,code,show live (.edge i) = true from rfl,List.append_assoc,List.singleton_append,
    show 2*i+3 = i+1+(i+1)+1 by omega]
  exact .next rfl (a.append b)

theorem emit (xs v : Word) (i : Nat) (t : Mask.Tape) (f : Word) (o : File) (z : Bool) :
    Run step ⟨.emit (xs.reverse++v) (i+xs.length) false,t,f,o,z⟩ (work i xs)
      ⟨.emit v i (live (chain i xs)),t,f,code (chain i xs)++o,z⟩ := by
  induction xs generalizing v i with
  | nil => exact .nil _
  | cons b xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show i+(xs.length+1) = i+1+xs.length by omega,work]
    refine (ih _ _).append ?_
    cases b with
    | false => exact .one rfl
    | true =>
      simp only [chain,hits,ite_true,Shape.chain,live_branch,show live (.edge i) = true from rfl,Bool.true_or]
      exact hit v i (chain (i+1) xs) t f o z

theorem attach (xs : Word) (q : Shape Nat) (t : Mask.Tape) (f : Word) (o : File) :
    let a := chain 0 xs
    let b := Shape.branch a q
    Run step ⟨.attach (live a) (live q) xs,t,f,code q++o,false⟩
      (xs.length+1+(work 0 xs+1)+1) ⟨.scan false [],t,live b::f,code b++o,false⟩ := by
  intro a b
  unfold b
  rw [live_branch,code_branch]
  have r := turn xs [] 0 t ((live a || live q)::f) (code q++o) (live a && live q)
  refine .next rfl (r.append ((emit xs [] 0 t _ _ _).append (.one ?_)))
  simp only [step,link,Bool.true_and,a]

end URMBitRun.Graph.Trim

#print axioms URMBitRun.Graph.Trim.toll_branch
#print axioms URMBitRun.Graph.Trim.priced
#print axioms URMBitRun.Graph.Trim.scan
#print axioms URMBitRun.Graph.Trim.emit
#print axioms URMBitRun.Graph.Trim.attach

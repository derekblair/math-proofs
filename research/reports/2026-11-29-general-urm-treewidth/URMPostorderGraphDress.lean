import URMPostorderGraphOccupy
import URMPostorderGraphSerial

/-!
Emit one chain of numbered adds or drops on top of a supplied
preorder body and arbitrary continuation. The reversed selector
chooses which names need a command. Read slot indices straight
from the output of Occupy, never converting them to numbers.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Dress
open URMSeparator.Slots
open Trial (Word)
open Script (Code)
open Serial (body node)
variable {p w t : Nat}

inductive State where
  | allot (s : Occupy.State) (sel : Word) (out : Serial.Tape)
  | ask (sel slots : Word) (out : Serial.Tape)
  | skip (sel slots : Word) (out : Serial.Tape)
  | stop (sel slots : Word) (out : Serial.Tape)
  | copy (sel slots : Word) (out : Serial.Tape)
  | tag (sel slots : Word) (out : Serial.Tape)
  | head (sel slots : Word) (out : Serial.Tape)
  deriving DecidableEq, Repr

def step (drop : Bool) : State → Option State
  | .allot s m o => match Occupy.step s with
    | some u => some (.allot u m o)
    | none => match s with
      | .run (.done xs) => some (.ask m xs o)
      | _ => none
  | .ask (false::m) (false::xs) o => some (.skip m xs o)
  | .ask (true::m) (false::xs) o => some (.stop m xs (none::o))
  | .ask .. => none
  | .skip m (true::xs) o => some (.skip m xs o)
  | .skip m xs o => some (.ask m xs o)
  | .stop m xs o => some (.copy m xs (some false::o))
  | .copy m (true::xs) o => some (.copy m xs (some true::o))
  | .copy m xs o => some (.tag m xs (some drop::o))
  | .tag m xs o => some (.head m xs (some false::o))
  | .head m xs o => some (.ask m xs (some true::o))

/-- Two bits per cell suffice for every stack alphabet. The
reserved control also covers the fixed choice of command. -/
def cells : State → Nat
  | .allot s m o => Occupy.cells s+m.length+o.length+2
  | .ask m xs o | .skip m xs o | .stop m xs o | .copy m xs o
  | .tag m xs o | .head m xs o => m.length+xs.length+o.length+6

theorem growth (drop : Bool) (s u : State) (e : step drop s = some u) :
    cells u ≤ cells s+1 := by
  unfold step at e
  split at e
  · split at e
    · rename_i z h
      cases e
      have := Occupy.growth _ _ h
      simp only [cells]; omega
    · split at e
      · cases e
        simp only [cells,Occupy.cells,Allot.cells]; omega
      · contradiction
  all_goals first | contradiction | (cases e; simp only [cells,List.length_cons]; omega)

def Aligned (xs : Word) : Prop := xs = [] ∨ ∃ ys, xs = false::ys

private theorem skip (drop : Bool) (m xs : Word) (o : Serial.Tape) (i : Nat) (h : Aligned xs) :
    Run (step drop) (.skip m (List.replicate i true ++ xs) o) (i+1) (.ask m xs o) := by
  induction i with
  | zero =>
    rcases h with rfl|⟨ys,rfl⟩ <;> exact .one rfl
  | succ i ih => exact .next rfl ih

private theorem copy (drop : Bool) (m xs : Word) (o : Serial.Tape) (i : Nat) (h : Aligned xs) :
    Run (step drop) (.copy m (List.replicate i true ++ xs) o) (i+3)
      (.ask m xs (some true::some false::some drop::(List.replicate i (some true) ++ o))) := by
  induction i generalizing o with
  | zero =>
    rcases h with rfl|⟨ys,rfl⟩ <;> exact .next rfl (.next rfl (.one rfl))
  | succ i ih =>
    rw [List.replicate_succ' (a := some true),List.append_assoc,List.singleton_append,
      show i+1+3 = i+3+1 by omega]
    exact .next rfl (ih _)

private theorem slot (i : Fin (t+1)) :
    (Tape.slot i).reverse = false::List.replicate i.val true := by
  simp [Tape.slot,Packet.unary]

def push (drop : Bool) (x : Nat) (i : Fin (t+1)) (d : Code p w t) :=
  if drop then Tree.drop x i d else Tree.add x i d

private theorem one (drop : Bool) (x : Nat) (i : Fin (t+1)) (d : Code p w t)
    (m xs : Word) (z : Serial.Tape) (h : Aligned xs) :
    Run (step drop) (.ask (true::m) ((Tape.slot i).reverse ++ xs) (body d ++ z))
      (i.val+5) (.ask m xs (body (push drop x i d) ++ z)) := by
  have a : body (push drop x i d) ++ z =
      some true::some false::some drop::(List.replicate i.val (some true) ++
        some false::none::(body d ++ z)) := by
    cases drop <;> simp [push,body,node,Tape.write,Tape.slot,Packet.unary,List.append_assoc]
  rw [slot,a]
  exact .next rfl (.next rfl (copy drop m xs _ _ h))

def select (used j : List Nat) : Word := j.map fun x => decide (x ∉ used)

def chain (drop : Bool) (r : Map t) (used : List Nat) (d : Code p w t) :
    List Nat → Code p w t
  | [] => d
  | x::xs =>
    let rest := chain drop r used d xs
    if x ∉ used then push drop x (r x) rest else rest

theorem chain_eq (drop : Bool) (r : Map t) (j used : List Nat) (d : Code p w t) :
    chain drop r used d j = if drop then lower r j used d else raise r j used d := by
  induction j with
  | nil => cases drop <;> rfl
  | cons x xs ih =>
    rw [chain,ih]
    cases drop <;> by_cases h : x ∈ used <;> simp [push,lower,raise,adds,drops,h]

private theorem scan (drop : Bool) (r : Map t) (j used : List Nat) (d : Code p w t)
    (m xs : Word) (z : Serial.Tape) (h : Aligned xs) :
    ∃ n, n ≤ j.length*(t+5) ∧
      Run (step drop) (.ask ((select used j).reverse ++ m)
        ((Allot.words r j).reverse ++ xs) (body d ++ z)) n
        (.ask m xs (body (chain drop r used d j) ++ z)) := by
  induction j generalizing m xs with
  | nil => exact ⟨0,Nat.zero_le _,.nil _⟩
  | cons x j ih =>
    have a : Aligned ((Tape.slot (r x)).reverse ++ xs) := by
      rw [slot,List.cons_append]
      exact .inr ⟨_,rfl⟩
    obtain ⟨n,b,u⟩ := ih (decide (x ∉ used)::m) _ a
    rw [List.length_cons,Nat.succ_mul,select,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,Allot.words,List.flatMap_cons,List.reverse_append,List.append_assoc,chain]
    have lt := (r x).isLt
    by_cases hit : x ∉ used
    · rw [ite_eq_left hit]
      rw [decide_eq_true hit] at u ⊢
      refine ⟨_,?_,u.append (one drop x (r x) _ m xs z h)⟩
      omega
    · rw [ite_eq_right hit]
      have no := decide_eq_false hit
      rw [no] at u ⊢
      have v : Run (step drop) (.ask (false::m) ((Tape.slot (r x)).reverse ++ xs)
          (body (chain drop r used d j) ++ z)) ((r x).val+2)
          (.ask m xs (body (chain drop r used d j) ++ z)) := by
        rw [slot]
        exact .next rfl (skip drop m xs _ _ h)
      exact ⟨n+((r x).val+2),by omega,u.append v⟩

private theorem allot (drop : Bool) (m : Word) (o : Serial.Tape)
    {s u : Occupy.State} {n : Nat} (a : Run Occupy.step s n u) :
    Run (step drop) (.allot s m o) n (.allot u m o) := by
  induction a with
  | nil => exact .nil _
  | next e _ ih => exact .next (by simp only [step,e]) ih

def start (j out used : List Nat) (r : Map t) (d : Code p w t) (z : Serial.Tape) :=
  State.allot (Occupy.start j out r) (select used j).reverse (body d ++ z)

def time (q t : Nat) := Occupy.time q t + (q*(t+5)+1)

theorem pass (drop : Bool) (j out used : List Nat) (r : Map t)
    (d : Code p w t) (z : Serial.Tape) (nd : j.Nodup) (room : j.length ≤ t+1) :
    let s := assign j out r
    let e := if drop then lower s j used d else raise s j used d
    ∃ n, n ≤ time j.length t ∧
      Run (step drop) (start j out used r d z) n (.ask [] [] (body e ++ z)) := by
  intro s e
  obtain ⟨i,b,a⟩ := Occupy.pass j out r nd room
  obtain ⟨k,l,v⟩ := scan drop s j used d [] [] z (.inl rfl)
  rw [List.append_nil,List.append_nil,chain_eq] at v
  exact ⟨_,Nat.add_le_add b (Nat.succ_le_succ l),
    (allot drop (select used j).reverse (body d ++ z) a).append (.next rfl v)⟩

theorem peak {drop : Bool} {j out used : List Nat} {r : Map t} {d : Code p w t}
    {z : Serial.Tape} (nd : j.Nodup) (room : j.length ≤ t+1)
    {i : Nat} {s : State} (u : Run (step drop) (start j out used r d z) i s) :
    i ≤ time j.length t ∧ cells s ≤ j.length*(t+2)+j.length+t+7+
      (body d).length+z.length+time j.length t := by
  obtain ⟨n,b,q⟩ := pass drop j out used r d z nd room
  have l := Nat.le_trans (q.split rfl u).1 b
  have c := u.growth cells (growth drop)
  simp only [start,cells,Occupy.start,Occupy.cells,select,List.length_map,List.length_reverse,
    List.length_append,List.length_nil] at c
  have := Allot.size j out r
  exact ⟨l,Nat.le_trans c (by omega)⟩

end URMBitRun.Graph.Dress

#print axioms URMBitRun.Graph.Dress.step
#print axioms URMBitRun.Graph.Dress.growth
#print axioms URMBitRun.Graph.Dress.chain_eq
#print axioms URMBitRun.Graph.Dress.pass
#print axioms URMBitRun.Graph.Dress.peak

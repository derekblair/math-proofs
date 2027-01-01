import URMPostorderGraphCommit

/-!
Read the saved root table in place. The close has already reversed
the sequence of rows, so each row starts with its delimiter and the
key bits are in forward order. Retain the most recent hit in this
scan. It is the first hit in table order. No assumption on ordering,
distinctness, payload length or payload content is needed to probe.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Readout
open Trial Script
open Script.Keyed (Entry pack)
open Trial.Switch (Stack)
variable {j : Nat}

inductive Mode where
  | pad | read | test | reset | clear | send | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  saved : Stack
  width : Nat
  key : Word
  back : Word
  data : Word
  hit : Bool
  same : Bool
  deriving DecidableEq, Repr

def start (s : Stack) (q : Word) (v : Nat) : State :=
  ⟨.pad,s,v,q,[],[],false,false⟩

def finish (s : Stack) (out : Word) : State :=
  ⟨.done,s,0,[],out,[],false,false⟩

def step (s : State) : Option State :=
  match s.pc with
  | .pad => match s.width with
    | 0 => some {s with pc := .read}
    | n+1 => some {s with width := n, data := false::s.data}
  | .read => match s.saved with
    | [] => none
    | none::xs => some {s with pc := .send, saved := xs, same := false}
    | some none::xs => some {s with pc := .test, saved := xs, same := true}
    | some (some x)::xs =>
      some {s with saved := xs, data := if s.same then x::s.data else s.data}
  | .test => match s.key with
    | [] => some {s with pc := .reset}
    | y::ys => match s.saved with
      | some (some x)::xs => some {s with
          key := ys, back := y::s.back, saved := xs, same := s.same && decide (x = y)}
      | _ => none
  | .reset => match s.back with
    | [] => some {s with pc := if s.same then .clear else .read}
    | b::bs => some {s with key := b::s.key, back := bs}
  | .clear => match s.data with
    | [] => some {s with pc := .read, hit := true}
    | _::xs => some {s with data := xs}
  | .send => match s.key with
    | _::ys => some {s with key := ys}
    | [] => match s.data with
      | b::bs => some {s with data := bs, back := b::s.back}
      | [] => some {s with pc := .done, back := s.hit::s.back, hit := false}
  | .done => none

/-- Three bits per saved symbol, five control bits and one reserved
output bit for the presence tag. -/
def cells (s : State) :=
  3*s.saved.length + s.width + s.key.length + s.back.length + s.data.length +
    if s.pc = .done then 5 else 6

theorem conserve (s t : State) (e : step s = some t) : cells t ≤ cells s := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp [cells, *] <;> omega)

private def bits (xs : Word) : Stack := (xs.map some).map some

private theorem pad (s : Stack) (q x : Word) (v : Nat) :
    Run step ⟨.pad,s,v,q,[],x,false,false⟩ (v+1)
      ⟨.read,s,0,q,[],List.replicate v false ++ x,false,false⟩ := by
  induction v generalizing x with
  | zero => exact .one rfl
  | succ v ih =>
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem test (q k b d : Word) (s : Stack) (h a : Bool)
    (len : k.length = q.length) :
    Run step ⟨.test,bits k ++ s,0,q,b,d,h,a⟩ (q.length+1)
      ⟨.reset,s,0,[],q.reverse ++ b,d,h,a && decide (k = q)⟩ := by
  induction q generalizing k b a with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at len
    subst k
    simp only [decide_true,Bool.and_true]
    exact .one rfl
  | cons y q ih =>
    cases k with
    | nil => simp at len
    | cons x k =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [show decide (x::k = y::q) = (decide (x = y) && decide (k = q)) by
        apply Bool.eq_iff_iff.mpr; simp,← Bool.and_assoc]
      exact .next rfl (ih _ _ _ len)

private theorem reset (s : Stack) (q b d : Word) (h a : Bool) :
    Run step ⟨.reset,s,0,q,b,d,h,a⟩ (b.length+1)
      ⟨if a then .clear else .read,s,0,b.reverse ++ q,[],d,h,a⟩ := by
  induction b generalizing q with
  | nil => exact .one rfl
  | cons x b ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .next rfl (ih _)

private theorem clear (s : Stack) (q d : Word) (h : Bool) :
    Run step ⟨.clear,s,0,q,[],d,h,true⟩ (d.length+1)
      ⟨.read,s,0,q,[],[],true,true⟩ := by
  induction d with
  | nil => exact .one rfl
  | cons _ _ ih => exact .next rfl ih

private theorem copy (s : Stack) (q x d : Word) :
    Run step ⟨.read,bits x ++ s,0,q,[],d,true,true⟩ x.length
      ⟨.read,s,0,q,[],x.reverse ++ d,true,true⟩ := by
  induction x generalizing d with
  | nil => exact .nil _
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .next rfl (ih _)

private theorem skip (s : Stack) (q x d : Word) (h : Bool) :
    Run step ⟨.read,bits x ++ s,0,q,[],d,h,false⟩ x.length
      ⟨.read,s,0,q,[],d,h,false⟩ := by
  induction x with
  | nil => exact .nil _
  | cons _ _ ih => exact .next rfl ih

def payload (v : Nat) (a : Option Word) : Word := a.getD (List.replicate v false)
def reply (v : Nat) (a : Option Word) : Word := a.isSome :: payload v a

private def hold (s : Stack) (q : Word) (v : Nat) (a : Option Word) (b : Bool) : State :=
  ⟨.read,s,0,q,[],(payload v a).reverse,a.isSome,b⟩

private theorem send (s : Stack) (q : Word) (v : Nat) (a : Option Word) (b : Bool) :
    Run step (hold (none::s) q v a b) (q.length+(payload v a).length+2)
      (finish s (reply v a)) := by
  have out (x y : Word) :
      Run step ⟨.send,s,0,[],y,x,a.isSome,false⟩ (x.length+1)
        (finish s (a.isSome::(x.reverse++y))) := by
    induction x generalizing y with
    | nil => exact .one rfl
    | cons _ _ ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      exact .next rfl (ih _)
  have release (k : Word) :
      Run step ⟨.send,s,0,k,[],(payload v a).reverse,a.isSome,false⟩ k.length
        ⟨.send,s,0,[],[],(payload v a).reverse,a.isSome,false⟩ := by
    induction k with
    | nil => exact .nil _
    | cons _ _ ih => exact .next rfl ih
  have r := (release q).append (out (payload v a).reverse [])
  rw [List.length_reverse,List.reverse_reverse,List.append_nil,← Nat.add_assoc] at r
  exact .next rfl r

def find (q : BitVec j) : List (Entry j) → Option Word
  | [] => none
  | x::xs => if x.1 = q then some x.2 else find q xs

private def rows (xs : List (Entry j)) : Stack :=
  (Lookup.encode (xs.map pack)).reverse.map some

private theorem cons (x : Entry j) (xs : List (Entry j)) (s : Stack) :
    rows (x::xs) ++ s = rows xs ++ some none :: (bits (word x.1) ++ (bits x.2 ++ s)) := by
  have row (w : Word) : (Lookup.frame w).reverse.map some = some none :: bits w := by
    rw [Lookup.frame,List.reverse_append,List.reverse_singleton,← List.map_reverse,
      List.reverse_reverse]
    rfl
  rw [rows,List.map_cons,Lookup.encode,List.flatMap_cons,List.reverse_append,List.map_append,
    row,pack]
  simp only [bits,List.map_append,List.append_assoc,List.cons_append]
  rfl

private theorem length_cons (x : Entry j) (xs : List (Entry j)) :
    (rows (x::xs)).length = (rows xs).length + (j+x.2.length+1) := by
  simp only [rows,Lookup.encode,List.map_cons,List.flatMap_cons,Lookup.frame,pack,
    List.length_map,List.length_reverse,List.length_append,List.length_cons,List.length_nil,
    length_word]
  omega

private theorem key_eq (x q : BitVec j) : word x = word q ↔ x = q := by
  constructor
  · intro e
    rw [← top_word x [],e,top_word]
  · exact congrArg word

/-- Charge replacement of an older hit to the bits stored by that
hit. The potential is the current payload length, even on absence. -/
private theorem scan (q : BitVec j) (v : Nat) (xs : List (Entry j)) (s : Stack) :
    ∃ n b, n + (payload v (find q xs)).length ≤ 2*(rows xs).length+2*xs.length+v ∧
      Run step (hold (rows xs ++ s) (word q) v none false) n
        (hold s (word q) v (find q xs) b) := by
  induction xs generalizing s with
  | nil =>
    refine ⟨0,false,?_,.nil _⟩
    simp [payload,find,rows,Lookup.encode]
  | cons x xs ih =>
    let t := bits x.2 ++ s
    let d := (payload v (find q xs)).reverse
    let h := (find q xs).isSome
    obtain ⟨n,b,le,prev⟩ := ih (some none :: (bits (word x.1) ++ t))
    have r := test (word q) (word x.1) [] d t h true (by rw [length_word,length_word])
    simp only [List.append_nil,Bool.true_and,key_eq] at r
    have u := reset t [] (word q).reverse d h (decide (x.1 = q))
    rw [List.length_reverse,List.reverse_reverse,List.append_nil] at u
    have cmp := r.append u
    rw [cons,length_cons,List.length_cons,find]
    by_cases eq : x.1 = q
    · rw [ite_eq_left eq]
      rw [decide_eq_true eq,ite_eq_left rfl] at cmp
      have c := clear t (word q) d h
      have p := copy s (word q) x.2 []
      rw [List.append_nil] at p
      refine ⟨_,true,?_,prev.append (.next rfl ((cmp.append c).append p))⟩
      simp only [d,List.length_reverse,length_word,payload,Option.getD_some] at le ⊢
      omega
    · rw [ite_eq_right eq]
      rw [decide_eq_false eq,ite_eq_right (by decide : false ≠ true)] at cmp
      have p := skip s (word q) x.2 d h
      refine ⟨_,false,?_,prev.append (.next rfl (cmp.append p))⟩
      rw [length_word]
      omega

def time (v j c m : Nat) := 2*v+j+2*c+2*m+3
def space (v j c r : Nat) := 3*(c+1+r)+v+j+6

/-- The input is the actual reversed table with its table delimiter.
Consume it, leave any deeper stack untouched and clear all scratch.
Here c counts row symbols (including row ends), m counts rows. -/
theorem pass (q : BitVec j) (v : Nat) (xs : List (Entry j)) (s : Stack) :
    let c := Switch.size (xs.map pack)
    ∃ n, n ≤ time v j c xs.length ∧
      Span step cells (space v j c s.length)
        (start (Switch.stash (xs.map pack) ++ s) (word q) v) n
        (finish s (reply v (find q xs))) ∧
      step (finish s (reply v (find q xs))) = none := by
  intro c
  have len : (rows xs).length = c := by simp only [rows,List.length_map,List.length_reverse,c,Switch.size]
  obtain ⟨n,b,le,r⟩ := scan q v xs (none::s)
  have first := pad (rows xs ++ none::s) (word q) [] v
  rw [List.append_nil] at first
  have init : Run step (start (Switch.stash (xs.map pack) ++ s) (word q) v) (v+1)
      (hold (rows xs ++ none::s) (word q) v none false) := by
    simpa only [start,Switch.stash,List.append_assoc,List.singleton_append,hold,payload,
      Option.getD_none,Option.isSome_none,List.reverse_replicate,rows] using first
  have all := (init.append r).append (send s (word q) v (find q xs) b)
  have bounded {x y : State} {i : Nat} (h : Run step x i y)
      (ok : cells x ≤ space v j c s.length) :
      Span step cells (space v j c s.length) x i y := by
    induction h with
    | nil => exact .stop ok
    | next e _ ih => exact .next ok e (ih (Nat.le_trans (conserve _ _ e) ok))
  refine ⟨_,?_,bounded all ?_,rfl⟩
  · rw [length_word]
    unfold time
    omega
  · simp [start,cells,Switch.stash,length_word,space,c,Switch.size] <;> omega

end URMBitRun.Graph.Readout

#print axioms URMBitRun.Graph.Readout.step
#print axioms URMBitRun.Graph.Readout.conserve
#print axioms URMBitRun.Graph.Readout.find
#print axioms URMBitRun.Graph.Readout.pass

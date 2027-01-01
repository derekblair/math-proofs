import URMPostorderGraphLedger

/-!
First-hit insertion on the accumulator tape. Scan the current row
onto a backup and a forward bit stack. Compare its key to the offered
key while turning the latter, then restore the offered key. A miss
keeps the backup. A hit removes the old backup and replaces that row
in front of the unread suffix. The only local rule call is competition
on the two forward payloads, in offered-first order.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Splice
open Trial Script
open Script.Keyed (Entry pack)
variable {t j R : Nat}

inductive Mode where
  | read | test (same : Bool) | restore (same : Bool)
  | drain | compete | erase | send | data | rewind | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  input : Lookup.Tape
  saved : Lookup.Tape
  key : Word
  back : Word
  payload : Word
  row : Word
  deriving DecidableEq, Repr

def start (tab : Lookup.Tape) (k v : Word) : State := ⟨.read,tab,[],k,[],v,[]⟩
def finish (tab : Lookup.Tape) : State := ⟨.done,tab,[],[],[],[],[]⟩

def cells (s : State) :=
  2*(s.input.length+s.saved.length)+s.key.length+s.back.length+s.payload.length+s.row.length+4

def step (best : Keyed.Best) (s : State) : Option State :=
  match s.pc with
  | .read => match s.input with
    | [] => some {s with pc := .send, input := [none]}
    | none::xs => some {s with pc := .test true, input := xs}
    | some b::xs =>
      some {s with input := xs, saved := some b::s.saved, row := b::s.row}
  | .test a => match s.key with
    | [] => some {s with pc := .restore a}
    | k::ks => match s.row with
      | [] => none
      | x::xs =>
        some {s with pc := .test (a && decide (k = x)), key := ks, back := k::s.back, row := xs}
  | .restore a => match s.back with
    | [] => if a then some {s with pc := .compete}
            else some {s with pc := .drain, saved := none::s.saved}
    | k::ks => some {s with key := k::s.key, back := ks}
  | .drain => match s.row with
    | [] => some {s with pc := .read}
    | _::xs => some {s with row := xs}
  | .compete => some {s with pc := .erase, payload := best s.payload s.row, row := []}
  | .erase => match s.saved with
    | some _::xs => some {s with saved := xs}
    | _ => some {s with pc := .send, input := none::s.input}
  | .send => match s.key with
    | [] => some {s with pc := .data}
    | b::bs => some {s with key := bs, input := some b::s.input}
  | .data => match s.payload with
    | [] => some {s with pc := .rewind}
    | b::bs => some {s with payload := bs, input := some b::s.input}
  | .rewind => match s.saved with
    | [] => some {s with pc := .done}
    | b::bs => some {s with saved := bs, input := b::s.input}
  | .done => none

def time (j R : Nat) := 6*Ledger.frame j R+j+R+4
def space (j R : Nat) := 2*Ledger.frame j R+j+R+4+2*time j R

section
variable (best : Keyed.Best) (R : Nat)

/-- Proof instrumentation. Only on actual competitions do we need a
length law. The executed step contains no length test. -/
def checked (s : State) : Option State :=
  match s.pc with
  | .compete => if (best s.payload s.row).length = s.payload.length ∧
      s.payload.length = R ∧ s.row.length = R then step best s else none
  | _ => step best s

theorem growth (s t : State) (e : checked best R s = some t) :
    step best s = some t ∧ cells t ≤ cells s + 2 := by
  have fit : s.pc = .compete → (best s.payload s.row).length = s.payload.length := by
    intro h
    simp only [checked,h] at e
    split at e
    · rename_i ok; exact ok.1
    · contradiction
  have a : step best s = some t := by
    unfold checked at e
    split at e <;> first | exact e | (split at e <;> first | exact e | contradiction)
  refine ⟨a,?_⟩
  unfold step at a
  split at a <;> repeat' split at a
  all_goals simp only [Option.some.injEq,reduceCtorEq] at a
  all_goals first | contradiction |
    (subst t; simp only [cells, *, List.length_cons,List.length_nil]; omega)

private theorem bounded {s t : State} {n cap : Nat} (r : Run (checked best R) s n t)
    (room : cells s + 2*n ≤ cap) : Span (step best) cells cap s n t := by
  induction r with
  | nil => exact .stop (by omega)
  | next e _ ih =>
    obtain ⟨a,b⟩ := growth best R _ _ e
    exact .next (by omega) a (ih (by omega))

private theorem rewind (s b : Lookup.Tape) :
    Run (checked best R) ⟨.rewind,s,b,[],[],[],[]⟩ (b.length+1) (finish (b.reverse ++ s)) := by
  induction b generalizing s with
  | nil => exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem write (k v : Word) (s b : Lookup.Tape) :
    Run (checked best R) ⟨.send,none::s,b,k,[],v,[]⟩ (k.length+v.length+b.length+3)
      (finish (b.reverse ++ (Lookup.frame (k++v) ++ s))) := by
  have keys (x : Word) (a : Lookup.Tape) :
      Run (checked best R) ⟨.send,a,b,x,[],v,[]⟩ (x.length+1)
        ⟨.data,x.reverse.map some ++ a,b,[],[],v,[]⟩ := by
    induction x generalizing a with
    | nil => exact .one rfl
    | cons _ _ ih =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
      exact .next rfl (ih _)
  have body (x : Word) (a : Lookup.Tape) :
      Run (checked best R) ⟨.data,a,b,[],[],x,[]⟩ (x.length+1)
        ⟨.rewind,x.reverse.map some ++ a,b,[],[],[],[]⟩ := by
    induction x generalizing a with
    | nil => exact .one rfl
    | cons _ _ ih =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
      exact .next rfl (ih _)
  rw [show k.length+v.length+b.length+3 = k.length+1+(v.length+1)+(b.length+1) by omega]
  simp only [Lookup.frame,List.reverse_append,List.map_append,List.append_assoc,List.singleton_append]
  exact ((keys k _).append (body v _)).append (rewind best R _ _)

private def Boundary (b : Lookup.Tape) := b.head?.getD none = none

private theorem erase (x k v : Word) (s b : Lookup.Tape) (ok : Boundary b) :
    Run (checked best R) ⟨.erase,s,x.map some ++ b,k,[],v,[]⟩ (x.length+1)
      ⟨.send,none::s,b,k,[],v,[]⟩ := by
  induction x with
  | nil =>
    cases b with
    | nil => exact .one rfl
    | cons y b =>
      cases y with
      | none => exact .one rfl
      | some => simp [Boundary] at ok
  | cons _ _ ih => exact .next rfl ih

private theorem drain (k v x : Word) (s b : Lookup.Tape) :
    Run (checked best R) ⟨.drain,s,b,k,[],v,x⟩ (x.length+1) ⟨.read,s,b,k,[],v,[]⟩ := by
  induction x with
  | nil => exact .one rfl
  | cons _ _ ih => exact .next rfl ih

private theorem read (x k v : Word) (s b : Lookup.Tape) :
    Run (checked best R) ⟨.read,Lookup.frame x ++ s,b,k,[],v,[]⟩ (x.length+1)
      ⟨.test true,s,x.map some ++ b,k,[],v,x⟩ := by
  have copy (z w : Word) (a : Lookup.Tape) :
      Run (checked best R) ⟨.read,z.map some ++ none::s,a,k,[],v,w⟩ (z.length+1)
        ⟨.test true,s,z.reverse.map some ++ a,k,[],v,z.reverse ++ w⟩ := by
    induction z generalizing w a with
    | nil => exact .one rfl
    | cons _ _ ih =>
      rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append,
        List.append_assoc,List.singleton_append]
      exact .next rfl (ih _ _)
  simpa only [Lookup.frame,List.append_assoc,List.singleton_append,List.length_reverse,
    List.reverse_reverse,List.append_nil] using copy x.reverse [] b

private theorem test (k x u v d : Word) (s b : Lookup.Tape) (a : Bool)
    (len : k.length = x.length) :
    Run (checked best R) ⟨.test a,s,b,k,d,v,x++u⟩ (k.length+1)
      ⟨.restore (a && decide (k = x)),s,b,[],k.reverse ++ d,v,u⟩ := by
  induction k generalizing x d a with
  | nil =>
    have : x = [] := List.length_eq_zero_iff.mp len.symm
    subst x
    simp only [decide_true,Bool.and_true]
    exact .one rfl
  | cons y k ih =>
    cases x with
    | nil => simp at len
    | cons z x =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [show decide (y::k = z::x) = (decide (y = z) && decide (k = x)) by
        apply Bool.eq_iff_iff.mpr; simp,← Bool.and_assoc]
      exact .next rfl (ih _ _ _ len)

private theorem restore (k d v u : Word) (s b : Lookup.Tape) (a : Bool) :
    Run (checked best R) ⟨.restore a,s,b,k,d,v,u⟩ (d.length+1)
      (if a then ⟨.compete,s,b,d.reverse++k,[],v,u⟩
       else ⟨.drain,s,none::b,d.reverse++k,[],v,u⟩) := by
  induction d generalizing k with
  | nil => cases a <;> exact .one rfl
  | cons _ _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem key_eq (x q : BitVec j) : word x = word q ↔ x = q := by
  constructor
  · intro e
    rw [← top_word x [],e,top_word]
  · exact congrArg word

private def tape (xs : List (Entry j)) := Lookup.encode (xs.map pack)

private theorem first (x : Entry j) (xs : List (Entry j)) :
    tape (x::xs) = Lookup.frame (pack x) ++ tape xs := rfl

private theorem backup (x : Word) (b : Lookup.Tape) :
    (none::(x.map some ++ b)).reverse = b.reverse ++ Lookup.frame x := by
  rw [List.reverse_cons,List.reverse_append,← List.map_reverse,List.append_assoc]
  rfl

end

variable {best : Keyed.Best} {branch : Keyed.Branch t j} {x : Table}

private theorem scan (lim : Ledger.Limited best branch R)
    (z : Entry j) (len : z.2.length = R) (xs : List (Entry j)) (b : Lookup.Tape)
    (fit : ∀ y ∈ xs, y.2.length = R) (ok : Boundary b) :
    ∃ n, n ≤ 6*(tape xs).length+b.length+j+R+4 ∧
      Run (checked best R) ⟨.read,tape xs,b,word z.1,[],z.2,[]⟩ n
        (finish (b.reverse ++ tape (Keyed.put best z xs))) := by
  induction xs generalizing b with
  | nil =>
    have w := write best R (word z.1) z.2 [] b
    rw [length_word,len] at w
    refine ⟨_,?_,.next rfl w⟩
    omega
  | cons y ys ih =>
    let a := (pack y).map some ++ b
    have size := fit y List.mem_cons_self
    have bytes : (pack y).length = j+R := by rw [pack,List.length_append,length_word,size]
    have r := read best R (pack y) (word z.1) z.2 (tape ys) b
    have q := test best R (word z.1) (word y.1) y.2 z.2 [] (tape ys) a true
      (by rw [length_word,length_word])
    simp only [List.append_nil,Bool.true_and,key_eq] at q
    have u := restore best R [] (word z.1).reverse z.2 y.2 (tape ys) a (decide (z.1 = y.1))
    rw [List.length_reverse,List.reverse_reverse,List.append_nil] at u
    have c := (r.append q).append u
    rw [bytes,length_word] at c
    rw [first,List.length_append,Keyed.put]
    have bill : (Lookup.frame (pack y)).length = j+R+1 := by
      simp only [Lookup.frame,List.length_append,List.length_map,List.length_reverse,bytes,
        List.length_singleton]
    by_cases same : z.1 = y.1
    · have rep : pack (y.1,best z.2 y.2) = word z.1 ++ best z.2 y.2 := by
        rw [same]
        rfl
      rw [ite_eq_left same,first,rep]
      rw [decide_eq_true same,ite_eq_left rfl] at c
      have width := lim.compete z.2 y.2 len size
      have pay : checked best R ⟨.compete,tape ys,a,word z.1,[],z.2,y.2⟩ =
          some ⟨.erase,tape ys,a,word z.1,[],best z.2 y.2,[]⟩ := by
        simp only [checked,width,len,size,and_self,ite_true]
        rfl
      have del := erase best R (pack y) (word z.1) (best z.2 y.2) (tape ys) b ok
      have w := write best R (word z.1) (best z.2 y.2) (tape ys) b
      rw [bytes] at del
      rw [length_word,width] at w
      refine ⟨_,?_,c.append (.next pay (del.append w))⟩
      omega
    · rw [ite_eq_right same,first]
      rw [decide_eq_false same,ite_eq_right (by decide : false ≠ true)] at c
      have d := drain best R (word z.1) z.2 y.2 (tape ys) (none::a)
      rw [size] at d
      obtain ⟨n,le,h⟩ := ih (none::a) (fun y' m => fit y' (List.mem_cons_of_mem _ m)) rfl
      unfold a at le h
      rw [backup,List.append_assoc] at h
      rw [List.length_cons,List.length_append,List.length_map,bytes] at le
      refine ⟨_,?_,(c.append d).append h⟩
      omega

/-- In particular every competition on this run has two full payloads. -/
theorem trace (lim : Ledger.Limited best branch R) (ok : Ledger.Packed j R x)
    (z : Keyed.Entry j) (len : z.2.length = R) :
    let a := start (Lookup.encode x) (word z.1) z.2
    ∃ n, n ≤ time j R ∧ cells a + 2*n ≤ space j R ∧ Run (checked best R) a n
      (finish (Lookup.encode (Keyed.insert j best (Keyed.pack z) x))) := by
  dsimp only
  have size := Ledger.size ok
  obtain ⟨xs,rfl,_,fit⟩ := ok
  obtain ⟨n,le,r⟩ := scan lim z len xs [] fit rfl
  rw [Keyed.insert_eq]
  change (tape xs).length ≤ Ledger.frame j R at size
  have small : n ≤ time j R := by unfold time; simp only [List.length_nil] at le; omega
  refine ⟨n,small,?_,r⟩
  unfold tape at size
  simp only [start,cells,space,List.length_nil,length_word,len]
  omega

/-- Leave the next accumulator in the original input bank, even when
the key is new. Internal work and scratch of the payload rule are excluded. -/
theorem pass (lim : Ledger.Limited best branch R) (ok : Ledger.Packed j R x)
    (z : Keyed.Entry j) (len : z.2.length = R) :
    ∃ n, n ≤ time j R ∧ Span (step best) cells (space j R)
      (start (Lookup.encode x) (word z.1) z.2) n
      (finish (Lookup.encode (Keyed.insert j best (Keyed.pack z) x))) ∧
      step best (finish (Lookup.encode (Keyed.insert j best (Keyed.pack z) x))) = none := by
  obtain ⟨n,small,room,r⟩ := trace lim ok z len
  exact ⟨n,small,bounded best R r room,rfl⟩

end URMBitRun.Graph.Splice

#print axioms URMBitRun.Graph.Splice.step
#print axioms URMBitRun.Graph.Splice.trace
#print axioms URMBitRun.Graph.Splice.pass

import URMPostorderGraphLinks

/-!
Recover deletion and side bits from the residual source side. A free
flag per surviving name drives the outer loop even at width zero.
For each name, scan the reached nodes once. The two tag cells enable
the input or output comparison, or neither for the source and sink.
Move the name back after each comparison and return the reached tape
after each name. Restore the dictionary and return both bit columns
in dictionary order. No count of reached nodes is supplied.
-/
set_option autoImplicit false

namespace URMBitRun.Graph.Recover
open URMSeparator VertexCut
open Links (Tape node name num tag)
variable {p : Nat}

abbrev Pair := Bool × Bool
def blank : Pair := (false, false)
def merge (a b : Pair) : Pair := (a.1 || b.1, a.2 || b.2)
def gate (a : Pair) (b : Bool) : Pair := (a.1 && b, a.2 && b)
def result (f : Bool) (a : Pair) : Pair := (f && (a.1 && !a.2), a.1)

inductive Mode where
  | next | scan | tagBit | cmp | rewind | reset | park | restore | flush | recall | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  clock : Nat
  spent : Nat
  dict : Tape
  via : Tape
  parked : Tape
  reached : Tape
  back : Tape
  freeBits : List Bool
  answers : Tape
  out : Tape
  found : Pair
  hits : Pair
  deriving DecidableEq, Repr

def start (p : Nat) (us xs : Tape) (fs : List Bool) : State :=
  ⟨.next, p, 0, us, [], [], xs, [], fs, [], [], blank, blank⟩

def finish (p : Nat) (us xs out : Tape) : State :=
  ⟨.done, p, 0, us, [], [], xs, [], [], [], out, blank, blank⟩

def step (s : State) : Option State :=
  match s.pc with
  | .next => match s.freeBits with
    | [] => some {s with pc := .flush}
    | _::_ => some {s with pc := .scan}
  | .scan => match s.reached with
    | [] => some {s with pc := .reset}
    | z::zs => some {s with pc := .tagBit, reached := zs, back := z::s.back,
                            hits := (z.1,z.1)}
  | .tagBit => match s.reached with
    | [] => none
    | z::zs => some {s with pc := .cmp, reached := zs, back := z::s.back,
                            hits := (s.hits.1 && !z.1, s.hits.2 && z.1)}
  | .cmp => match s.clock with
    | 0 => some {s with pc := .rewind, found := merge s.found s.hits, hits := blank}
    | c+1 => match s.dict, s.reached with
      | x::us, z::zs => some {s with
          clock := c, spent := s.spent+1, dict := us, via := x::s.via
          reached := zs, back := z::s.back, hits := gate s.hits (decide (x = z))}
      | _, _ => none
  | .rewind => match s.spent with
    | 0 => some {s with pc := .scan}
    | k+1 => match s.via with
      | [] => none
      | x::xs => some {s with clock := s.clock+1, spent := k, dict := x::s.dict, via := xs}
  | .reset => match s.back with
    | [] => some {s with pc := .park}
    | z::zs => some {s with reached := z::s.reached, back := zs}
  | .park => match s.clock with
    | 0 => some {s with pc := .restore}
    | c+1 => match s.dict with
      | [] => none
      | x::us => some {s with clock := c, spent := s.spent+1, dict := us, parked := x::s.parked}
  | .restore => match s.spent with
    | k+1 => some {s with clock := s.clock+1, spent := k}
    | 0 => match s.freeBits with
      | [] => none
      | f::fs => some {s with pc := .next, freeBits := fs, found := blank,
                              answers := result f s.found :: s.answers}
  | .flush => match s.answers with
    | [] => some {s with pc := .recall}
    | a::as => some {s with answers := as, out := a::s.out}
  | .recall => match s.parked with
    | [] => some {s with pc := .done}
    | x::xs => some {s with parked := xs, dict := x::s.dict}
  | .done => none

/-- Two unary stacks, seven pairs of stacks, one flag stack and eight control bits. -/
def cells (s : State) := s.clock + s.spent + 2*(s.dict.length + s.via.length +
  s.parked.length + s.reached.length + s.back.length + s.answers.length + s.out.length) +
  s.freeBits.length + 8

theorem halt (p : Nat) (us xs out : Tape) : step (finish p us xs out) = none := rfl

/-- Recording an answer replaces one free bit with two bits. -/
theorem monotone (s t : State) (e : step s = some t) : cells s ≤ cells t := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq, reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp only [cells, *, List.length_cons] <;> omega)

theorem bounded {s t : State} {n : Nat} (h : Run step s n t) : Span step cells (cells t) s n t := by
  induction h with
  | nil => exact .stop (Nat.le_refl _)
  | next e _ ih =>
    exact .next (Nat.le_trans (monotone _ _ e) (ih.bound (.nil _) (Nat.zero_le _))) e ih

private theorem retime {s t : State} {n m : Nat} (h : Run step s n t) (e : n = m) :
    Run step s m t := e ▸ h

/-! ### One reached node -/

def tape (p : Nat) (xs : List Node) := xs.flatMap (node p)

theorem tape_length (p : Nat) (xs : List Node) :
    (tape p xs).length = xs.length * (p+2) := by
  induction xs with
  | nil => simp [tape]
  | cons v xs ih =>
    change (node p v ++ tape p xs).length = _
    rw [List.length_append, Links.length_node, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

def bits (x : Nat) (xs : List Node) : Pair :=
  (decide (Node.input x ∈ xs), decide (Node.output x ∈ xs))

private def kind : Node → Pair
  | .input _ => (true,false)
  | .output _ => (false,true)
  | _ => blank

private theorem readTags (p : Nat) (v : Node) (us park xs back ans : Tape)
    (fs : List Bool) (a : Pair) :
    Run step ⟨.scan,p,0,us,[],park,node p v ++ xs,back,fs,ans,[],a,blank⟩ 2
      ⟨.cmp,p,0,us,[],park,name p v ++ xs,(tag v).reverse ++ back,fs,ans,[],a,kind v⟩ := by
  cases v <;> exact .next rfl (.one rfl)

private theorem cmp (q row us via park xs back ans : Tape)
    (fs : List Bool) (a b : Pair) (k : Nat) (len : row.length = q.length) :
    Run step ⟨.cmp,q.length,k,q ++ us,via,park,row ++ xs,back,fs,ans,[],a,b⟩ (q.length+1)
      ⟨.rewind,0,k+q.length,us,q.reverse ++ via,park,xs,row.reverse ++ back,fs,ans,[],
        merge a (gate b (decide (q = row))),blank⟩ := by
  induction q generalizing row via back b k with
  | nil =>
    have : row = [] := List.length_eq_zero_iff.mp len
    subst row
    simp only [decide_true, show gate b true = b by simp [gate]]
    exact .one rfl
  | cons y q ih =>
    cases row with
    | nil => simp at len
    | cons x row =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      have eq : gate b (decide (y::q = x::row)) =
          gate (gate b (decide (y = x))) (decide (q = row)) := by
        rw [show decide (y::q = x::row) = (decide (y = x) && decide (q = row)) by
          apply Bool.eq_iff_iff.mpr; simp]
        simp only [gate, Bool.and_assoc]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
        eq, show k + (q.length+1) = k+1+q.length by omega]
      exact .next rfl (ih row (y::via) (x::back) _ (k+1) len)

private theorem rewind (c : Nat) (us via park xs back ans : Tape) (fs : List Bool) (a : Pair) :
    Run step ⟨.rewind,c,via.length,us,via,park,xs,back,fs,ans,[],a,blank⟩ (via.length+1)
      ⟨.scan,c+via.length,0,via.reverse ++ us,[],park,xs,back,fs,ans,[],a,blank⟩ := by
  induction via generalizing c us with
  | nil => exact .one rfl
  | cons y via ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      show c+(via.length+1) = c+1+via.length by omega]
    exact .next rfl (ih (c+1) (y::us))

private theorem hit (x : BitVec p) (v : Node) (hv : num v < 2^p) :
    gate (kind v) (decide (Dict.entry x = name p v)) = bits x.toNat [v] := by
  have eq : Dict.entry x = name p v ↔ x.toNat = num v := by
    rw [name, Dict.entry_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  rw [show decide (Dict.entry x = name p v) = decide (x.toNat = num v) by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, eq]]
  cases v <;> simp [kind, blank, gate, bits, num]
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]

private theorem oneNode (x : BitVec p) (v : Node) (us park xs back ans : Tape)
    (fs : List Bool) (a : Pair) (hv : num v < 2^p) :
    Run step ⟨.scan,p,0,Dict.entry x ++ us,[],park,node p v ++ xs,back,fs,ans,[],a,blank⟩
      (2*p+4) ⟨.scan,p,0,Dict.entry x ++ us,[],park,xs,(node p v).reverse ++ back,fs,ans,[],
        merge a (bits x.toNat [v]),blank⟩ := by
  have t := readTags p v (Dict.entry x ++ us) park xs back ans fs a
  have m := cmp (Dict.entry x) (name p v) us [] park xs ((tag v).reverse ++ back) ans fs a
    (kind v) 0 (by rw [Dict.length_entry, Links.length_name])
  rw [Dict.length_entry, Nat.zero_add, List.append_nil, hit x v hv] at m
  have r := rewind 0 us (Dict.entry x).reverse park xs
    ((name p v).reverse ++ ((tag v).reverse ++ back)) ans fs (merge a (bits x.toNat [v]))
  rw [List.length_reverse, Dict.length_entry, Nat.zero_add, List.reverse_reverse] at r
  rw [show (node p v).reverse ++ back =
    (name p v).reverse ++ ((tag v).reverse ++ back) by rw [node,List.reverse_append,List.append_assoc]]
  exact retime ((t.append m).append r) (by omega)

/-! ### Scan, rewind and advance one dictionary entry -/

private theorem scan (x : BitVec p) (xs : List Node) (us park back ans : Tape)
    (fs : List Bool) (a : Pair) (fit : ∀ v ∈ xs, num v < 2^p) :
    Run step ⟨.scan,p,0,Dict.entry x ++ us,[],park,tape p xs,back,fs,ans,[],a,blank⟩
      (xs.length*(2*p+4)+1)
      ⟨.reset,p,0,Dict.entry x ++ us,[],park,[],(tape p xs).reverse ++ back,fs,ans,[],
        merge a (bits x.toNat xs),blank⟩ := by
  induction xs generalizing back a with
  | nil =>
    rw [show merge a (bits x.toNat []) = a by simp [merge,bits],List.length_nil,Nat.zero_mul]
    exact .one rfl
  | cons v xs ih =>
    have c := oneNode x v us park (tape p xs) back ans fs a (fit _ List.mem_cons_self)
    have eq : merge a (bits x.toNat (v :: xs)) =
        merge (merge a (bits x.toNat [v])) (bits x.toNat xs) := by
      simp [merge, bits, Bool.or_assoc]
    rw [show tape p (v::xs) = node p v ++ tape p xs from List.flatMap_cons,
      List.reverse_append, List.append_assoc, eq, List.length_cons, Nat.succ_mul]
    exact retime (c.append (ih _ _ (fun y h => fit y (List.mem_cons_of_mem _ h)))) (by omega)

private theorem reset (p : Nat) (us park xs back ans : Tape) (fs : List Bool) (a : Pair) :
    Run step ⟨.reset,p,0,us,[],park,xs,back,fs,ans,[],a,blank⟩ (back.length+1)
      ⟨.park,p,0,us,[],park,back.reverse ++ xs,[],fs,ans,[],a,blank⟩ := by
  induction back generalizing xs with
  | nil => exact .one rfl
  | cons z back ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact .next rfl (ih (z::xs))

private theorem parkName (k : Nat) (q us park xs ans : Tape) (fs : List Bool) (a : Pair) :
    Run step ⟨.park,q.length,k,q ++ us,[],park,xs,[],fs,ans,[],a,blank⟩ (q.length+1)
      ⟨.restore,0,k+q.length,us,[],q.reverse ++ park,xs,[],fs,ans,[],a,blank⟩ := by
  induction q generalizing k park with
  | nil => exact .one rfl
  | cons y q ih =>
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      show k+(q.length+1) = k+1+q.length by omega]
    exact .next rfl (ih (k+1) (y::park))

private theorem restore (c k : Nat) (us park xs ans : Tape)
    (f : Bool) (fs : List Bool) (a : Pair) :
    Run step ⟨.restore,c,k,us,[],park,xs,[],f::fs,ans,[],a,blank⟩ (k+1)
      ⟨.next,c+k,0,us,[],park,xs,[],fs,result f a :: ans,[],blank,blank⟩ := by
  induction k generalizing c with
  | zero => exact .one rfl
  | succ k ih =>
    rw [show c+(k+1) = c+1+k by omega]
    exact .next rfl (ih (c+1))

def cost (p n : Nat) := n*(3*p+6) + 2*p+5

private theorem oneName (x : BitVec p) (xs : List Node) (us park ans : Tape)
    (f : Bool) (fs : List Bool) (fit : ∀ v ∈ xs, num v < 2^p) :
    Run step ⟨.next,p,0,Dict.entry x ++ us,[],park,tape p xs,[],f::fs,ans,[],blank,blank⟩
      (cost p xs.length)
      ⟨.next,p,0,us,[],(Dict.entry x).reverse ++ park,tape p xs,[],fs,
        result f (bits x.toNat xs) :: ans,[],blank,blank⟩ := by
  have s := scan x xs us park [] ans (f::fs) blank fit
  rw [List.append_nil, show merge blank (bits x.toNat xs) = bits x.toNat xs by
    simp [merge,blank]] at s
  have r := reset p (Dict.entry x ++ us) park [] (tape p xs).reverse ans (f::fs) (bits x.toNat xs)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,tape_length] at r
  have m := parkName 0 (Dict.entry x) us park (tape p xs) ans (f::fs) (bits x.toNat xs)
  rw [Dict.length_entry,Nat.zero_add] at m
  have b := restore 0 p us ((Dict.entry x).reverse ++ park) (tape p xs) ans f fs (bits x.toNat xs)
  rw [Nat.zero_add] at b
  have h := ((s.append r).append m).append b
  rw [show cost p xs.length =
    xs.length*(2*p+4)+1 + (xs.length*(p+2)+1) + (p+1) + (p+1) + 1 by
      unfold cost
      rw [show 3*p+6 = 2*p+4+(p+2) by omega, Nat.mul_add xs.length (2*p+4)]
      omega]
  exact .next rfl h

/-! ### All names and the two return passes -/

def isFree (A C : List Nat) (x : Nat) := decide (x ∉ A ∧ x ∉ C)
def flags (U A C : List Nat) := U.map (isFree A C)
def results (U A C : List Nat) (xs : List Node) : Tape :=
  U.map fun x => result (isFree A C x) (bits x xs)

private theorem namesPass (us : List (BitVec p)) (A C : List Nat) (xs : List Node)
    (park ans : Tape) (fit : ∀ v ∈ xs, num v < 2^p) :
    Run step ⟨.next,p,0,Dict.file us,[],park,tape p xs,[],flags (us.map BitVec.toNat) A C,
      ans,[],blank,blank⟩ (us.length * cost p xs.length)
      ⟨.next,p,0,[],[],(Dict.file us).reverse ++ park,tape p xs,[],[],
        (results (us.map BitVec.toNat) A C xs).reverse ++ ans,[],blank,blank⟩ := by
  induction us generalizing park ans with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact .nil _
  | cons x us ih =>
    have h := oneName x xs (Dict.file us) park ans (isFree A C x.toNat)
      (flags (us.map BitVec.toNat) A C) fit
    simp only [List.map_cons, Cursor.file_cons, List.length_cons, Nat.succ_mul, List.reverse_append,
      show results (x.toNat :: us.map BitVec.toNat) A C xs =
        result (isFree A C x.toNat) (bits x.toNat xs) :: results (us.map BitVec.toNat) A C xs
        from rfl, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact retime (h.append (ih _ _)) (Nat.add_comm _ _)

private theorem flush (p : Nat) (park xs ans out : Tape) :
    Run step ⟨.flush,p,0,[],[],park,xs,[],[],ans,out,blank,blank⟩ (ans.length+1)
      ⟨.recall,p,0,[],[],park,xs,[],[],[],ans.reverse ++ out,blank,blank⟩ := by
  induction ans generalizing out with
  | nil => exact .one rfl
  | cons a ans ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih (a::out))

private theorem recallNames (p : Nat) (us park xs out : Tape) :
    Run step ⟨.recall,p,0,us,[],park,xs,[],[],[],out,blank,blank⟩ (park.length+1)
      (finish p (park.reverse ++ us) xs out) := by
  induction park generalizing us with
  | nil => exact .one rfl
  | cons x park ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih (x::us))

def time (p d n : Nat) := d*(n*(3*p+6)+3*p+6)+3
def space (p d n : Nat) := p+2*(d*p+n*(p+2)+d)+8

theorem call (us : List (BitVec p)) (A C : List Nat) (xs : List Node)
    (fit : ∀ v ∈ xs, num v < 2^p) :
    Run step (start p (Dict.file us) (tape p xs) (flags (us.map BitVec.toNat) A C))
      (time p us.length xs.length)
      (finish p (Dict.file us) (tape p xs) (results (us.map BitVec.toNat) A C xs)) := by
  let out := results (us.map BitVec.toNat) A C xs
  have len : out.length = us.length := by simp only [out,results,List.length_map]
  have h := namesPass us A C xs [] [] fit
  simp only [List.append_nil] at h
  have a := flush p (Dict.file us).reverse (tape p xs) out.reverse []
  rw [List.length_reverse,len,List.reverse_reverse,List.append_nil] at a
  have b := recallNames p [] (Dict.file us).reverse (tape p xs) out
  rw [List.length_reverse,Dict.length_file,List.reverse_reverse,List.append_nil] at b
  exact retime (h.append (.next rfl (a.append b))) (by
    rw [time, show xs.length*(3*p+6)+3*p+6 = cost p xs.length+p+1 by unfold cost; omega,
      Nat.mul_add us.length _ 1, Nat.mul_one, Nat.mul_add us.length (cost p xs.length)]
    omega)

theorem peak (us : List (BitVec p)) (A C : List Nat) (xs : List Node) :
    cells (finish p (Dict.file us) (tape p xs) (results (us.map BitVec.toNat) A C xs)) =
      space p us.length xs.length := by
  simp only [cells,finish,space,Dict.length_file,tape_length,results,List.length_map,List.length_nil]
  omega

theorem pass (us : List (BitVec p)) (A C : List Nat) (xs : List Node)
    (fit : ∀ v ∈ xs, num v < 2^p) :
    Span step cells (space p us.length xs.length)
      (start p (Dict.file us) (tape p xs) (flags (us.map BitVec.toNat) A C))
      (time p us.length xs.length)
      (finish p (Dict.file us) (tape p xs) (results (us.map BitVec.toNat) A C xs)) := by
  rw [← peak us A C xs]
  exact bounded (call us A C xs fit)

def eval : Nat → State → State
  | 0, s => s
  | k+1, s => eval k ((step s).getD s)

theorem eval_exact {s t : State} {n : Nat} (h : Run step s n t) : eval n s = t := by
  induction h with
  | nil => rfl
  | next e _ ih => rw [eval, e]; exact ih

/-! ### Interpreting the two columns -/

/-- Read deletion flags against the restored dictionary. -/
def decode : List Nat → Tape → List Nat
  | x::us, a::as => if a.1 then x :: decode us as else decode us as
  | _, _ => []

theorem decode_results (U A C : List Nat) (xs : List Node) :
    decode U (results U A C xs) = deleted U A C (fun v => decide (v ∈ xs)) := by
  induction U with
  | nil => rfl
  | cons x us ih =>
    rw [show results (x::us) A C xs = result (isFree A C x) (bits x xs) :: results us A C xs
      from rfl, decode, ih]
    by_cases h : x ∉ A ∧ x ∉ C <;>
      simp [deleted, free, List.filter_cons, h, result, bits, isFree]

theorem side_results (U A C : List Nat) (xs : List Node) :
    (results U A C xs).map Prod.snd = U.map (fun x => decide (Node.input x ∈ xs)) := by
  rw [results, List.map_map]
  rfl

/-- On a successful cut, the first column decodes to the exact list
returned by the search. The second is its side function on every
surviving name, including the names chosen for deletion. -/
theorem search_eq (adj : Nat → Nat → Bool) (us : List (BitVec p)) (A C : List Nat)
    (r : Nat) (xs : List Node) (fit : ∀ v ∈ xs, num v < 2^p)
    (h : Flow.decideCut (network adj (us.map BitVec.toNat) A C r) .source .sink r = some xs) :
    let U := us.map BitVec.toNat
    let initial := start p (Dict.file us) (tape p xs) (flags U A C)
    let out := (eval (time p us.length xs.length) initial).out
    (search adj U A C r).map (fun y => (y.1, U.map y.2)) =
      some (decode U out, out.map Prod.snd) := by
  dsimp only
  rw [eval_exact (call us A C xs fit), search, h]
  simp only [finish, decode_results, side_results, Option.map_some]

end URMBitRun.Graph.Recover

#print axioms URMBitRun.Graph.Recover.step
#print axioms URMBitRun.Graph.Recover.halt
#print axioms URMBitRun.Graph.Recover.monotone
#print axioms URMBitRun.Graph.Recover.bounded
#print axioms URMBitRun.Graph.Recover.tape_length
#print axioms URMBitRun.Graph.Recover.call
#print axioms URMBitRun.Graph.Recover.peak
#print axioms URMBitRun.Graph.Recover.pass
#print axioms URMBitRun.Graph.Recover.eval_exact
#print axioms URMBitRun.Graph.Recover.decode_results
#print axioms URMBitRun.Graph.Recover.side_results
#print axioms URMBitRun.Graph.Recover.search_eq

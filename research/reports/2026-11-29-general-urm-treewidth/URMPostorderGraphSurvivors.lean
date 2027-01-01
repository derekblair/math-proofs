import URMPostorderGraphLimits
import URMPostorderGraphDictionary

/-!
The separator call takes its terminals from a prefix. Subtract the
choices from the name count while turning them, restore them while
recording the roles and pad the roles with the nonterminal suffix.
The last role is now on top. Turning the dictionary cell by cell
puts the high bit of the last name on top as well. Write the original
tape back and route each name to the required outputs in the same pass.
No width or name is stored in the controller.
-/
set_option autoImplicit false

namespace URMBitRun.Graph.Survivors
open Terminals (Stack decode paint put)
open URMSeparator.TerminalSearch (Mark)

abbrev Tape := Probe.Tape
abbrev Role := Option (Option Bool)

inductive Mode where
  | debit | tag | fill | turn | pick | write (r : Role) | rewind | done
  deriving DecidableEq, Repr

structure Bank where
  input : Tape
  live : Tape
  twin : Tape
  left : Tape
  right : Tape
  gone : Tape
  n : Nat
  m : Nat
  terminal : List Bool
  free : List Bool
  a : List Bool
  c : List Bool
  z : Nat
  deriving DecidableEq, Repr

def blank (i : Tape) : Bank := ⟨i,[],[],[],[],[],0,0,[],[],[],[],0⟩

/-- The three terminal choices and a fourth code for a free vertex. -/
def flag (r : Role) (b : Bank) : Bank :=
  match r with
  | some none => {b with z := b.z+1}
  | _ => {b with
      n := b.n+1
      m := b.m+1
      terminal := r.isSome :: b.terminal
      free := r.isNone :: b.free
      a := if r = some (some true) then true :: b.a else b.a
      c := if r = some (some false) then true :: b.c else b.c}

/-- Used with a singleton tape in one transition. -/
def send (r : Role) (t : Tape) (b : Bank) : Bank :=
  match r with
  | some none => {b with input := t ++ b.input, gone := t ++ b.gone}
  | _ => {b with
      input := t ++ b.input
      live := t ++ b.live
      twin := t ++ b.twin
      left := if r = some (some true) then t ++ b.left else b.left
      right := if r = some (some false) then t ++ b.right else b.right}

structure State where
  pc : Mode
  clock : Nat
  spent : Nat
  due : Nat
  saved : Nat
  choices : Stack
  via : Stack
  roles : List Role
  tape : Tape
  out : Bank
  deriving DecidableEq, Repr

def step (s : State) : Option State :=
  match s.pc with
  | .debit => match s.choices with
    | [] => some {s with pc := .tag}
    | x::xs => match s.due with
      | 0 => none
      | k+1 => some {s with due := k, saved := s.saved+1, choices := xs, via := x::s.via}
  | .tag => match s.via with
    | [] => some {s with pc := .fill}
    | x::xs => some {s with choices := x::s.choices, via := xs, roles := some x::s.roles}
  | .fill => match s.due with
    | 0 => some {s with pc := .turn}
    | k+1 => some {s with due := k, saved := s.saved+1, roles := none::s.roles}
  | .turn => match s.out.input with
    | [] => some {s with pc := .pick}
    | x::xs => some {s with tape := x::s.tape, out := {s.out with input := xs}}
  | .pick => match s.roles with
    | [] => some {s with pc := .done}
    | r::rs => some {s with pc := .write r, roles := rs, out := flag r s.out}
  | .write r => match s.clock with
    | 0 => some {s with pc := .rewind}
    | k+1 => match s.tape with
      | [] => none
      | x::xs => some {s with
          clock := k
          spent := s.spent+1
          tape := xs
          out := send r [x] s.out}
  | .rewind => match s.spent with
    | 0 => some {s with pc := .pick}
    | k+1 => some {s with clock := s.clock+1, spent := k}
  | .done => none

variable {p : Nat}

def start (p d : Nat) (i : Tape) (w : Stack) : State :=
  ⟨.debit,p,0,d,0,w,[],[],[],blank i⟩

def finish (p d : Nat) (w : Stack) (b : Bank) : State :=
  ⟨.done,p,0,0,d,w,[],[],[],b⟩

def time (p d q : Nat) := d*(3*p+4)+q+5
def space (p d q : Nat) := p+6*d+2*q+8*(d*p)+4

theorem halt (p d : Nat) (w : Stack) (b : Bank) : step (finish p d w b) = none := rfl

/-- Four control bits, unary counts, two bits for each role, each
choice and each name cell. Flag and count outputs are charged separately. -/
def cells (s : State) :=
  s.clock+s.spent+s.due+s.saved+2*(s.choices.length+s.via.length+s.roles.length)+
  2*(s.tape.length+s.out.input.length+s.out.live.length+s.out.twin.length+
     s.out.left.length+s.out.right.length+s.out.gone.length)+
  s.out.n+s.out.m+s.out.terminal.length+s.out.free.length+
  s.out.a.length+s.out.c.length+s.out.z+4

/-- Each pending position needs at most five new flags or count
marks. One name cell can appear on at most four output tapes. -/
def credit (s : State) := cells s + 5*s.due + 5*s.via.length + 3*s.roles.length +
  6*s.tape.length + match s.pc with
    | .debit | .tag | .fill | .turn => 6*s.out.input.length
    | _ => 0

set_option maxHeartbeats 1000000 in
theorem conserve (s t : State) (e : step s = some t) : credit t ≤ credit s := by
  obtain ⟨pc,l,k,d,n,w,v,rs,tape,b⟩ := s
  cases pc
  case' pick =>
    cases rs
    case' cons r _ => rcases r with _ | (_ | (_ | _))
  case' write r => rcases r with _ | (_ | (_ | _))
  all_goals simp only [step] at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq, reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp [credit,cells, *,flag,send] <;> omega)

private theorem bound {s t : State} {n K : Nat} (h : Run step s n t) (le : credit s ≤ K) :
    Span step cells K s n t := by
  have cheap (u : State) : cells u ≤ credit u := by unfold credit; omega
  induction h with
  | nil => exact .stop (Nat.le_trans (cheap _) le)
  | next e _ ih => exact .next (Nat.le_trans (cheap _) le) e (ih (Nat.le_trans (conserve _ _ e) le))

private theorem retime {s t : State} {n k : Nat} (r : Run step s n t) (e : n = k) :
    Run step s k t := e ▸ r

/-! ### Alignment -/

private theorem debit (p d a : Nat) (w v : Stack) (i : Tape) :
    Run step ⟨.debit,p,0,w.length+d,a,w,v,[],[],blank i⟩ (w.length+1)
      ⟨.tag,p,0,d,a+w.length,[],w.reverse ++ v,[],[],blank i⟩ := by
  induction w generalizing v a with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    exact .one rfl
  | cons x w ih =>
    rw [List.length_cons,Nat.succ_add,List.reverse_cons,List.append_assoc,List.singleton_append,
      show a+(w.length+1) = a+1+w.length by omega]
    exact .next rfl (ih (a+1) (x::v))

private theorem tag (p d a : Nat) (w v : Stack) (rs : List Role) (i : Tape) :
    Run step ⟨.tag,p,0,d,a,w,v,rs,[],blank i⟩ (v.length+1)
      ⟨.fill,p,0,d,a,v.reverse ++ w,[],v.reverse.map some ++ rs,[],blank i⟩ := by
  induction v generalizing w rs with
  | nil => exact .one rfl
  | cons x v ih =>
    simp only [List.length_cons,List.reverse_cons,List.map_append,List.append_assoc,
      List.singleton_append,List.map_cons,List.map_nil]
    exact .next rfl (ih (x::w) (some x::rs))

private theorem fill (p d a : Nat) (w : Stack) (rs : List Role) (i : Tape) :
    Run step ⟨.fill,p,0,d,a,w,[],rs,[],blank i⟩ (d+1)
      ⟨.turn,p,0,0,a+d,w,[],List.replicate d none ++ rs,[],blank i⟩ := by
  induction d generalizing a rs with
  | zero => exact .one rfl
  | succ d ih =>
    rw [List.replicate_succ',List.append_assoc,List.singleton_append,
      show a+(d+1) = a+1+d by omega]
    exact .next rfl (ih (a+1) (none::rs))

private theorem turn (p d : Nat) (w : Stack) (rs : List Role) (i t : Tape) :
    Run step ⟨.turn,p,0,0,d,w,[],rs,t,blank i⟩ (i.length+1)
      ⟨.pick,p,0,0,d,w,[],rs,i.reverse ++ t,blank []⟩ := by
  induction i generalizing t with
  | nil => exact .one rfl
  | cons x i ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .next rfl (ih (x::t))

theorem align (p d : Nat) (w : Stack) (i : Tape) :
    Run step (start p (w.length+d) i w) (2*w.length+d+i.length+4)
      ⟨.pick,p,0,0,w.length+d,w,[],List.replicate d none ++ w.map some,i.reverse,blank []⟩ := by
  have a := debit p d 0 w [] i
  have b := tag p d w.length [] w.reverse [] i
  have c := fill p d w.length w (w.map some) i
  have f := turn p (w.length+d) w (List.replicate d none ++ w.map some) i []
  simp only [Nat.zero_add,List.append_nil,List.length_reverse,List.reverse_reverse] at a b f
  exact retime (((a.append b).append c).append f) (by omega)

/-! ### Routing -/

private theorem write (r : Role) (d k : Nat) (w : Stack) (rs : List Role) (u t : Tape) (b : Bank) :
    Run step ⟨.write r,u.length,k,0,d,w,[],rs,u ++ t,b⟩ (u.length+1)
      ⟨.rewind,0,k+u.length,0,d,w,[],rs,t,send r u.reverse b⟩ := by
  induction u generalizing b k with
  | nil => rcases r with _ | (_ | (_ | _)) <;> exact .one rfl
  | cons x u ih =>
    have eq : send r (x::u).reverse b = send r u.reverse (send r [x] b) := by
      rcases r with _ | (_ | (_ | _)) <;> simp [send,List.reverse_cons]
    rw [eq,List.length_cons,show k+(u.length+1) = k+1+u.length by omega]
    exact .next rfl (ih (k+1) (send r [x] b))

private theorem rewind (p k d : Nat) (w : Stack) (rs : List Role) (t : Tape) (b : Bank) :
    Run step ⟨.rewind,p,k,0,d,w,[],rs,t,b⟩ (k+1)
      ⟨.pick,p+k,0,0,d,w,[],rs,t,b⟩ := by
  induction k generalizing p with
  | zero => exact .one rfl
  | succ k ih =>
    rw [show p+(k+1) = p+1+k by omega]
    exact .next rfl (ih (p+1))

private theorem oneName (r : Role) (d : Nat) (w : Stack) (rs : List Role)
    (x : BitVec p) (t : Tape) (b : Bank) :
    Run step ⟨.pick,p,0,0,d,w,[],r::rs,(Dict.entry x).reverse ++ t,b⟩ (2*p+3)
      ⟨.pick,p,0,0,d,w,[],rs,t,send r (Dict.entry x) (flag r b)⟩ := by
  have a := write r d 0 w rs (Dict.entry x).reverse t (flag r b)
  have c := rewind 0 p d w rs t (send r (Dict.entry x) (flag r b))
  simp only [List.length_reverse,Dict.length_entry,Nat.zero_add,List.reverse_reverse] at a c
  rw [show 2*p+3 = (p+1+(p+1))+1 by omega]
  exact .next rfl (a.append c)

def bundle (U V A C Z : List (BitVec p)) (terminal : BitVec p → Bool) : Bank :=
  ⟨Dict.file U,Dict.file V,Dict.file V,Dict.file A,Dict.file C,Dict.file Z,
    V.length,V.length,V.map terminal,V.map (fun x => !(terminal x)),
    List.replicate A.length true,List.replicate C.length true,Z.length⟩

def output (xs : List (BitVec p)) (f : BitVec p → Role) : Bank :=
  bundle xs (xs.filter fun x => decide (f x ≠ some none))
    (xs.filter fun x => decide (f x = some (some true)))
    (xs.filter fun x => decide (f x = some (some false)))
    (xs.filter fun x => decide (f x = some none)) (fun x => (f x).isSome)

private theorem output_cons (x : BitVec p) (xs : List (BitVec p)) (f : BitVec p → Role) :
    output (x::xs) f = send (f x) (Dict.entry x) (flag (f x) (output xs f)) := by
  cases h : f x with
  | none => simp [output,bundle,Dict.file,h,send,flag]
  | some c =>
    rcases c with _ | (_ | _) <;>
      simp [output,bundle,Dict.file,h,send,flag,List.replicate_succ]

private theorem scan (xs : List (BitVec p)) (f : BitVec p → Role)
    (d : Nat) (w : Stack) (rs : List Role) (t : Tape) :
    Run step ⟨.pick,p,0,0,d,w,[],(xs.map f).reverse ++ rs,(Dict.file xs).reverse ++ t,blank []⟩
      (xs.length*(2*p+3)) ⟨.pick,p,0,0,d,w,[],rs,t,output xs f⟩ := by
  induction xs generalizing rs t with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact .nil _
  | cons x xs ih =>
    have file : Dict.file (x::xs) = Dict.entry x ++ Dict.file xs := List.flatMap_cons
    rw [file,List.reverse_append,List.append_assoc,List.map_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append,output_cons,List.length_cons,Nat.succ_mul]
    exact (ih (f x::rs) ((Dict.entry x).reverse ++ t)).append
      (oneName (f x) d w rs x t (output xs f))

theorem route (U : List (BitVec p)) (f : BitVec p → Role) (w : Stack) (n : Nat)
    (size : U.length = w.length+n)
    (aligned : (U.map f).reverse = List.replicate n none ++ w.map some) :
    Span step cells (space p U.length w.length)
      (start p U.length (Dict.file U) w) (time p U.length w.length)
      (finish p U.length w (output U f)) := by
  have a := align p n w (Dict.file U)
  rw [← size,Dict.length_file] at a
  have b := scan U f U.length w [] []
  rw [List.append_nil,List.append_nil,aligned] at b
  have last : Run step ⟨.pick,p,0,0,U.length,w,[],[],[],output U f⟩ 1
      (finish p U.length w (output U f)) := .one rfl
  refine bound (retime ((a.append b).append last) ?_) ?_
  · simp only [time,Nat.mul_add,Nat.mul_left_comm U.length 3 p,Nat.mul_left_comm U.length 2 p]
    omega
  · simp only [start,blank,credit,cells,space,Dict.length_file,List.length_nil]
    omega

/-! ### The prefix used in the recursive separator construction -/

def mark (W : List (BitVec p)) (w : Stack) := decode (W.map BitVec.toNat) w
def classify (W : List (BitVec p)) (w : Stack) (x : BitVec p) : Role :=
  if x ∈ W then some (mark W w x.toNat) else none

def survivors (U W : List (BitVec p)) (w : Stack) :=
  U.filter fun x => decide (mark W w x.toNat ≠ none)

def gone (U W : List (BitVec p)) (w : Stack) :=
  U.filter fun x => (mark W w x.toNat).isNone

def side (W : List (BitVec p)) (w : Stack) (b : Bool) :=
  W.filter fun x => decide (mark W w x.toNat = some b)

def result (U W : List (BitVec p)) (w : Stack) : Bank :=
  let A := side W w true
  let C := side W w false
  bundle U (survivors U W w) A C (gone U W w) (fun x => decide (x ∈ A ∨ x ∈ C))

private theorem away (q : Mark) (W : List Nat) (cs : Stack) (x : Nat) (h : x ∉ W) :
    paint W q cs x = q x := by
  induction W generalizing cs q with
  | nil => rfl
  | cons y ys ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      obtain ⟨ne,tail⟩ := List.ne_and_not_mem_of_not_mem_cons h
      rw [paint,ih _ _ tail,put,ite_eq_right ne]

private theorem marks (q : Mark) (W : List Nat) (cs : Stack)
    (nd : W.Nodup) (len : cs.length = W.length) : W.map (paint W q cs) = cs := by
  induction W generalizing q cs with
  | nil => cases cs <;> simp_all
  | cons x xs ih =>
    cases cs with
    | nil => simp at len
    | cons c cs =>
      obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,paint,away _ _ _ _ ne,ih _ _ tail (by simpa using len)]
      simp [put]

variable {W R : List (BitVec p)} {w : Stack}

private theorem roles_eq (nd : ((W ++ R).map BitVec.toNat).Nodup)
    (len : w.length = W.length) :
    ((W ++ R).map (classify W w)).reverse = List.replicate R.length none ++ w.map some := by
  rw [List.map_append,List.nodup_append] at nd
  have tail : R.map (classify W w) = List.replicate R.length none := by
    apply List.map_eq_replicate_iff.mpr
    intro x hx
    have miss : x ∉ W := fun h => nd.2.2 _ (List.mem_map.mpr ⟨x,h,rfl⟩) _
      (List.mem_map.mpr ⟨x,hx,rfl⟩) rfl
    simp [classify,miss]
  have front : W.map (classify W w) = w.reverse.map some := by
    have m : (W.map BitVec.toNat).map (mark W w) = w.reverse :=
      marks _ _ _ nd.1 (by simp [len])
    rw [← m,List.map_map,List.map_map]
    apply List.map_congr_left
    intro x hx
    simp [classify,hx]
  rw [List.map_append,tail,front,List.reverse_append,List.reverse_replicate,
    List.map_reverse,List.reverse_reverse]

theorem unmarked (W : List (BitVec p)) (w : Stack) (x : BitVec p)
    (h : x ∉ W) : mark W w x.toNat = some true := by
  have miss : x.toNat ∉ W.map BitVec.toNat := by
    simpa [List.mem_map,BitVec.toNat_inj] using h
  exact away (fun _ => some true) _ w.reverse _ miss

private theorem cutSide (nd : ((W ++ R).map BitVec.toNat).Nodup) (w : Stack) (b : Bool) :
    ((W ++ R).filter fun x => decide (classify W w x = some (some b))) = side W w b := by
  rw [List.map_append,List.nodup_append] at nd
  have right : (R.filter fun x => decide (classify W w x = some (some b))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have miss : x ∉ W := fun h => nd.2.2 _ (List.mem_map.mpr ⟨x,h,rfl⟩) _
      (List.mem_map.mpr ⟨x,hx,rfl⟩) rfl
    simp [classify,miss]
  rw [List.filter_append,right,List.append_nil,side]
  apply List.filter_congr
  intro x hx
  simp [classify,hx]

theorem output_eq (nd : ((W ++ R).map BitVec.toNat).Nodup) (w : Stack) :
    output (W ++ R) (classify W w) = result (W ++ R) W w := by
  have live : ((W ++ R).filter fun x => decide (classify W w x ≠ some none)) =
      survivors (W ++ R) W w := by
    apply List.filter_congr
    intro x _
    by_cases h : x ∈ W
    · simp [classify,h]
    · simp [classify,h,unmarked W w x h]
  have drop : ((W ++ R).filter fun x => decide (classify W w x = some none)) =
      gone (W ++ R) W w := by
    apply List.filter_congr
    intro x _
    by_cases h : x ∈ W
    · cases e : mark W w x.toNat <;> simp [classify,h,e]
    · simp [classify,h,unmarked W w x h]
  have flags : (survivors (W ++ R) W w).map (fun x => (classify W w x).isSome) =
      (survivors (W ++ R) W w).map
        (fun x => decide (x ∈ side W w true ∨ x ∈ side W w false)) := by
    apply List.map_congr_left
    intro x hx
    have alive : mark W w x.toNat ≠ none := of_decide_eq_true (List.mem_filter.mp hx).2
    rcases e : mark W w x.toNat with _ | (_ | _)
    · contradiction
    all_goals by_cases h : x ∈ W <;> simp [classify,side,h,e]
  have other := congrArg (List.map (!·)) flags
  simp only [List.map_map,Function.comp_def] at other
  simp only [output,result,live,drop,cutSide nd,bundle,flags,other]

/-- The filtered lists have exactly the name order of the guarded client. -/
theorem names (U W : List (BitVec p)) (w : Stack) :
    let V := U.map BitVec.toNat
    let T := W.map BitVec.toNat
    let m := decode T w
    let Z := Limits.deleted V m
    (gone U W w).map BitVec.toNat = Z ∧
    (survivors U W w).map BitVec.toNat = (V.filter fun x => decide (x ∉ Z)) ∧
    ∀ b, (side W w b).map BitVec.toNat = (T.filter fun x => decide (m x = some b)) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [gone,mark,Limits.deleted,List.filter_map,Function.comp_def]
  · rw [List.filter_map,survivors]
    apply congrArg (List.map BitVec.toNat)
    apply List.filter_congr
    intro x hx
    have mem : x.toNat ∈ U.map BitVec.toNat := List.mem_map.mpr ⟨x,hx,rfl⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,mark,decide_eq_true_eq,Limits.deleted,List.mem_filter,
      mem,true_and,Option.isNone_iff_eq_none]
    exact ⟨fun h => of_decide_eq_true h,fun h => decide_eq_true h⟩
  · intro b
    rw [side,List.filter_map]
    apply congrArg (List.map BitVec.toNat)
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,mark,decide_eq_true_eq]
    exact ⟨fun h => of_decide_eq_true h,fun h => decide_eq_true h⟩

/-- The extra bit stream flags precisely the free vertices for recovery. -/
theorem free_eq (U W : List (BitVec p)) (w : Stack) :
    let A := (side W w true).map BitVec.toNat
    let C := (side W w false).map BitVec.toNat
    (result U W w).free =
      ((survivors U W w).map BitVec.toNat).map (fun x => decide (x ∉ A ∧ x ∉ C)) := by
  have mem (x : BitVec p) (ys : List (BitVec p)) :
      x.toNat ∈ ys.map BitVec.toNat ↔ x ∈ ys := by
    simp [List.mem_map,BitVec.toNat_inj]
  dsimp only [result,bundle]
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
    not_or,mem]

/-- Using exactly these three surviving name lists implements the
logical cut query at the residual budget. -/
theorem cut_eq (adj : Nat → Nat → Bool) (U W : List (BitVec p)) (w : Stack) (r : Nat) :
    (URMSeparator.VertexCut.search adj ((survivors U W w).map BitVec.toNat)
      ((side W w true).map BitVec.toNat) ((side W w false).map BitVec.toNat) r).isSome =
      Limits.cut adj (U.map BitVec.toNat) (W.map BitVec.toNat) w r := by
  obtain ⟨_,live,colors⟩ := names U W w
  rw [live,colors,colors]
  rfl

theorem pass (nd : ((W ++ R).map BitVec.toNat).Nodup) (len : w.length = W.length) :
    Span step cells (space p (W ++ R).length w.length)
      (start p (W ++ R).length (Dict.file (W ++ R)) w)
      (time p (W ++ R).length w.length)
      (finish p (W ++ R).length w (result (W ++ R) W w)) := by
  rw [← output_eq nd w]
  exact route _ _ _ R.length (by rw [List.length_append,len]) (roles_eq nd len)

theorem prefix_pass (U : List (BitVec p)) (q : Nat) (nd : (U.map BitVec.toNat).Nodup)
    (len : w.length = (U.take q).length) :
    Span step cells (space p U.length w.length)
      (start p U.length (Dict.file U) w) (time p U.length w.length)
      (finish p U.length w (result U (U.take q) w)) := by
  have r := pass (W := U.take q) (R := U.drop q) (by rw [List.take_append_drop]; exact nd) len
  rwa [List.take_append_drop] at r

/-- Trace evaluation for executable checks. Neither the total transition
count nor the logical lists are inputs to the step function. -/
def eval : Nat → State → State
  | 0, s => s
  | k+1, s => eval k ((step s).getD s)

theorem eval_exact {s t : State} {n : Nat} (h : Run step s n t) : eval n s = t := by
  induction h with
  | nil => rfl
  | next e _ ih => rw [eval,e]; exact ih

theorem eval_prefix (U : List (BitVec p)) (q : Nat) (nd : (U.map BitVec.toNat).Nodup)
    (len : w.length = (U.take q).length) :
    eval (time p U.length w.length) (start p U.length (Dict.file U) w) =
      finish p U.length w (result U (U.take q) w) :=
  eval_exact (prefix_pass U q nd len).run

end URMBitRun.Graph.Survivors

#print axioms URMBitRun.Graph.Survivors.step
#print axioms URMBitRun.Graph.Survivors.cells
#print axioms URMBitRun.Graph.Survivors.halt
#print axioms URMBitRun.Graph.Survivors.conserve
#print axioms URMBitRun.Graph.Survivors.align
#print axioms URMBitRun.Graph.Survivors.route
#print axioms URMBitRun.Graph.Survivors.output_eq
#print axioms URMBitRun.Graph.Survivors.unmarked
#print axioms URMBitRun.Graph.Survivors.names
#print axioms URMBitRun.Graph.Survivors.free_eq
#print axioms URMBitRun.Graph.Survivors.cut_eq
#print axioms URMBitRun.Graph.Survivors.pass
#print axioms URMBitRun.Graph.Survivors.prefix_pass
#print axioms URMBitRun.Graph.Survivors.eval_exact
#print axioms URMBitRun.Graph.Survivors.eval_prefix

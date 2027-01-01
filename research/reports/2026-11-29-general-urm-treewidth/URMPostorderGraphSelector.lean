import URMPostorderGraphDirectory
import URMPostorderGraphDictionary

/-!
Turn a counted junction tape and test each name against a second
counted tape. The query is built as the first tape is restored.
Reading the last name first leaves the absence flags in assignment
order. Both name counts are unary, including at name width zero.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Selector
open Probe (Tape)
open Trial (Word)
open Write (Fields)
open URMSeparator.Slots
variable {p t : Nat}

inductive Mode where
  | turn | row | load | ask | erase | reset | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  todo : Nat
  held : Nat
  clock : Nat
  spent : Nat
  src : Tape
  back : Tape
  probe : Probe.State
  out : Word
  deriving DecidableEq, Repr

def step (s : State) : Option State :=
  let q := s.probe
  match s.pc with
  | .turn => match s.src with
    | b::bs => some {s with src := bs, back := b::s.back}
    | [] => some {s with pc := .row}
  | .row => match s.todo with
    | m+1 => some {s with pc := .load, todo := m, held := s.held+1}
    | 0 => some {s with pc := .reset}
  | .load => match s.clock with
    | 0 => some {s with pc := .ask}
    | k+1 => match s.back with
      | [] => none
      | b::bs => some {s with clock := k, spent := s.spent+1, back := bs, src := b::s.src,
                               probe := {q with query := b::q.query}}
  | .ask => match Probe.step q with
    | some u => some {s with probe := u}
    | none => if q.pc = .done then some {s with pc := .erase, out := (!q.seen)::s.out}
              else none
  | .erase => match s.spent with
    | 0 => some {s with pc := .row, probe := {q with pc := .row, seen := false}}
    | k+1 => match q.query with
      | [] => none
      | _::bs => some {s with clock := s.clock+1, spent := k, probe := {q with query := bs}}
  | .reset => match s.held with
    | n+1 => some {s with held := n, todo := s.todo+1}
    | 0 => some {s with pc := .done}
  | .done => none

/-- Reserve two query bits per clock mark and one bit per unissued flag. -/
def credit (s : State) :=
  s.todo+s.held+s.clock+s.spent+2*(s.src.length+s.back.length)+
    Probe.cells s.probe+s.out.length+3+2*s.clock+
      match s.pc with
      | .load | .ask => s.todo+1
      | .turn | .row | .erase => s.todo
      | .reset | .done => 0

theorem conserve (s z : State) (e : step s = some z) : credit z ≤ credit s := by
  obtain ⟨pc,m,n,c,k,x,y,q,o⟩ := s
  cases pc with
  | ask =>
    simp only [step] at e
    split at e
    · rename_i u h
      cases e
      rw [credit,credit,Probe.conserve _ _ h]
      exact Nat.le_refl _
    · split at e
      · cases e; simp only [credit,List.length_cons]; omega
      · contradiction
  | done => contradiction
  | turn | row | load | erase | reset =>
    simp only [step] at e
    repeat' split at e
    all_goals try contradiction
    all_goals
      cases e
      simp only [credit,Probe.cells, *,List.length_cons,List.length_nil]
      omega

def fee (p d : Nat) := 2*p+Probe.time d p+4
def time (p n d : Nat) := n*p+n*fee p d+n+3
def space (p n d : Nat) := 2*n+3*p+2*(n*p)+d+2*(d*p)+8

def flags (xs ys : List (BitVec p)) := xs.map fun x => decide (x ∉ ys)

def start (xs ys : List (BitVec p)) : State :=
  ⟨.turn,xs.length,0,p,0,Dict.file xs,[],Dict.idle ys,[]⟩

def finish (xs ys : List (BitVec p)) : State :=
  {start xs ys with pc := .done, out := flags xs ys}

private theorem turn (m p : Nat) (x y : Tape) (q : Probe.State) :
    Run step ⟨.turn,m,0,p,0,x,y,q,[]⟩ (x.length+1)
      ⟨.row,m,0,p,0,[],x.reverse++y,q,[]⟩ := by
  induction x generalizing y with
  | nil => exact .one rfl
  | cons b x ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem load (m n k d : Nat) (u x y a b : Tape) (o : Word) :
    Run step ⟨.load,m,n,u.length,k,x,u++y,Probe.start d a b,o⟩ (u.length+1)
      ⟨.ask,m,n,0,k+u.length,u.reverse++x,y,Probe.start d (u.reverse++a) b,o⟩ := by
  induction u generalizing k x a with
  | nil => exact .one rfl
  | cons v u ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      show k+(u.length+1) = k+1+u.length by omega]
    exact .next rfl (ih _ _ _)

private theorem ask (m n : Nat) (x y : Tape) (o : Word) (u : BitVec p) (ys : List (BitVec p)) :
    Run step ⟨.ask,m,n,0,p,x,y,Probe.start ys.length (Dict.entry u) (Dict.file ys),o⟩
      (Probe.time ys.length p+1)
      ⟨.erase,m,n,0,p,x,y,Probe.finish ys.length (Dict.entry u) (Dict.file ys)
        (decide (u ∈ ys)),decide (u ∉ ys)::o⟩ := by
  have a := Probe.probe (ys.map Dict.entry) (Dict.entry u) (by
    intro z hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    rw [Dict.length_entry,Dict.length_entry])
  have eq : (ys.map Dict.entry).any (fun z => decide (z = Dict.entry u)) = decide (u ∈ ys) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true,Dict.entry_eq]
  rw [eq,List.length_map,Dict.length_entry,← List.flatMap_def] at a
  have lift {q r : Probe.State} {i : Nat} (h : Run Probe.step q i r) :
      Run step ⟨.ask,m,n,0,p,x,y,q,o⟩ i ⟨.ask,m,n,0,p,x,y,r,o⟩ := by
    induction h with
    | nil => exact .nil _
    | next e _ ih => exact .next (by simp [step,e]) ih
  exact (lift a.run).append (.one (by simp [step,Probe.finish,Probe.step,Dict.file]))

private theorem erase (m n c d : Nat) (x y u b : Tape) (v : Bool) (o : Word) :
    Run step ⟨.erase,m,n,c,u.length,x,y,Probe.finish d u b v,o⟩ (u.length+1)
      ⟨.row,m,n,c+u.length,0,x,y,Probe.start d [] b,o⟩ := by
  induction u generalizing c with
  | nil => exact .one rfl
  | cons a u ih =>
    rw [List.length_cons,show c+(u.length+1) = c+1+u.length by omega]
    exact .next rfl (ih _)

theorem one (m n : Nat) (x y : Tape) (o : Word) (u : BitVec p) (ys : List (BitVec p)) :
    Run step ⟨.row,m+1,n,p,0,x,(Dict.entry u).reverse++y,Dict.idle ys,o⟩ (fee p ys.length)
      ⟨.row,m,n+1,p,0,Dict.entry u++x,y,Dict.idle ys,decide (u ∉ ys)::o⟩ := by
  let a := Dict.entry u++x
  have r := load m (n+1) 0 ys.length (Dict.entry u).reverse x y [] (Dict.file ys) o
  have h := ask m (n+1) a y o u ys
  have z := erase m (n+1) 0 ys.length a y (Dict.entry u) (Dict.file ys)
    (decide (u ∈ ys)) (decide (u ∉ ys)::o)
  simp only [List.length_reverse,Dict.length_entry,List.reverse_reverse,Nat.zero_add,
    List.append_nil] at r z
  rw [show fee p ys.length = p+1+(Probe.time ys.length p+1)+(p+1)+1 by unfold fee; omega]
  exact .next rfl ((r.append h).append z)

theorem scan (xs ys : List (BitVec p)) (m n : Nat) (x y : Tape) (o : Word) :
    Run step ⟨.row,m+xs.length,n,p,0,x,(Dict.file xs).reverse++y,Dict.idle ys,o⟩
      (xs.length*fee p ys.length)
      ⟨.row,m,n+xs.length,p,0,Dict.file xs++x,y,Dict.idle ys,flags xs ys++o⟩ := by
  induction xs generalizing m y with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact .nil _
  | cons u xs ih =>
    have e : Dict.file (u::xs) = Dict.entry u++Dict.file xs := List.flatMap_cons
    rw [List.length_cons,show m+(xs.length+1) = m+1+xs.length by omega,Nat.succ_mul,
      e,List.reverse_append,List.append_assoc,List.append_assoc]
    exact (ih (m+1) ((Dict.entry u).reverse++y)).append
      (one m (n+xs.length) (Dict.file xs++x) y (flags xs ys++o) u ys)

private theorem reset (m n p : Nat) (x : Tape) (q : Probe.State) (o : Word) :
    Run step ⟨.reset,m,n,p,0,x,[],q,o⟩ (n+1) ⟨.done,m+n,0,p,0,x,[],q,o⟩ := by
  induction n generalizing m with
  | zero => exact .one rfl
  | succ n ih =>
    rw [show m+(n+1) = m+1+n by omega]
    exact .next rfl (ih _)

theorem pass (xs ys : List (BitVec p)) :
    Span step credit (space p xs.length ys.length) (start xs ys)
      (time p xs.length ys.length) (finish xs ys) := by
  have a := turn xs.length p (Dict.file xs) [] (Dict.idle ys)
  have b := scan xs ys 0 0 [] [] []
  have c := reset 0 xs.length p (Dict.file xs) (Dict.idle ys) (flags xs ys)
  simp only [Dict.length_file,List.append_nil,Nat.zero_add] at a b c
  have r := a.append (b.append (.next rfl c))
  have bound {s z : State} {i : Nat} (h : Run step s i z) (le : credit s ≤ space p xs.length ys.length) :
      Span step credit (space p xs.length ys.length) s i z := by
    induction h with
    | nil => exact .stop le
    | next e _ ih => exact .next le e (ih (Nat.le_trans (conserve _ _ e) le))
  rw [show time p xs.length ys.length =
    xs.length*p+1+(xs.length*fee p ys.length+(xs.length+1+1)) by unfold time; omega]
  exact bound r (by
    simp only [credit,start,space,Probe.cells,Dict.idle,Probe.start,List.length_nil,Dict.length_file]
    omega)

theorem absent (xs ys : List (BitVec p)) :
    flags xs ys = (xs.map BitVec.toNat).map fun x => decide (x ∉ ys.map BitVec.toNat) := by
  rw [flags,List.map_map]
  apply List.map_congr_left
  intro x _
  have h : x.toNat ∈ ys.map BitVec.toNat ↔ x ∈ ys := by
    simp [List.mem_map,BitVec.toNat_inj]
  simp only [Function.comp_apply,h]

/-- The returned name tapes and their counters stay live throughout
the edit sweep. The flags change owners at the handoff. -/
inductive Work where
  | test (drop : Bool) (slots : Word) (f : Fields) (s : State)
  | edit (s : State) (e : Edits.State)
  deriving DecidableEq, Repr

def move : Work → Option Work
  | .test d u f s => match step s with
    | some z => some (.test d u f z)
    | none => if s.pc = .done then
        some (.edit {s with out := []} ⟨.turn,d,u,[],s.out,f⟩)
      else none
  | .edit s e => (Edits.step e).map (.edit s)

def area : Work → Nat
  | .test _ u f s => credit s+u.length+f.size+2
  | .edit s e => credit s+Edits.cells e+2

def duration (p n d t : Nat) := time p n d+(n*(2*t+3)+2+1)
def limit (p n d t : Nat) (f : Fields) := space p n d+(f.size+n*(3*t+5)+4)+2

theorem selected (drop : Bool) (xs ys : List (BitVec p)) (out : List Nat) (r : Map t)
    (f : Fields) (h : Directory.Agrees (xs.map BitVec.toNat) (ys.map BitVec.toNat) out) :
    let j := xs.map BitVec.toNat
    let u := (Directory.file j r).rev
    let z := Work.edit {finish xs ys with out := []}
      ⟨.done,drop,u,[],[],Directory.edits t drop (Directory.file j r) (ys.map BitVec.toNat) f⟩
    let n := time p xs.length ys.length + (Edits.time r j + 1)
    n ≤ duration p xs.length ys.length t ∧
      Span move area (limit p xs.length ys.length t f) (.test drop u f (start xs ys)) n z ∧
      move z = none := by
  intro j u z n
  let keep := fun x => decide (x ∉ out)
  have ne : flags xs ys = j.map keep := by
    rw [absent]
    apply List.map_congr_left
    intro x hx
    simp only [keep,h x hx]
  have len : j.length = xs.length := List.length_map _
  obtain ⟨le,b⟩ := Edits.budget drop r j keep f
  rw [len] at le b
  let B := limit p xs.length ys.length t f
  let s := {finish xs ys with out := []}
  have before : Edits.cells (Edits.start drop r j keep f) ≤ f.size+xs.length*(3*t+5)+4 :=
    b.bound (.nil _) (Nat.zero_le _)
  have a := (pass xs ys).lift (g := move) (space := area) (limit := B)
    (Work.test drop u f) (by
      intro v bound
      simp only [area,B,limit,u,Directory.file]
      simp only [Edits.cells,Edits.start] at before
      omega) (by intro v w e; simp only [move,e])
  have parked : credit s ≤ space p xs.length ys.length := by
    simp only [credit,s,finish,start,space,Probe.cells,Dict.idle,Probe.start,
      List.length_nil,Dict.length_file]
    omega
  have c := b.lift (g := move) (space := area) (limit := B) (Work.edit s)
    (by intro v bound; simp only [area,B,limit]; omega)
    (by intro v w e; simp only [move,e,Option.map_some])
  have bridge : move (.test drop u f (finish xs ys)) =
      some (.edit s (Edits.start drop r j keep f)) := by
    change some (Work.edit s ⟨.turn,drop,u,[],flags xs ys,f⟩) = _
    rw [ne]
    rfl
  have stop : area (.test drop u f (finish xs ys)) ≤ B := by
    simp only [area,B,limit,u,Directory.file]
    simp only [credit,s,finish,start,List.length_nil] at parked
    simp only [credit,finish,start,flags,List.length_map,List.length_nil]
    simp only [Edits.cells,Edits.start,List.length_map,len] at before
    omega
  have dest : z = .edit s (Edits.finish drop r j keep f) := by
    unfold z
    rw [Directory.selected _ _ _ _ _ _ h]
    rfl
  rw [dest]
  exact ⟨Nat.add_le_add_left (Nat.succ_le_succ le) _,a.append (.next stop bridge c),rfl⟩

end URMBitRun.Graph.Selector

#print axioms URMBitRun.Graph.Selector.step
#print axioms URMBitRun.Graph.Selector.conserve
#print axioms URMBitRun.Graph.Selector.one
#print axioms URMBitRun.Graph.Selector.scan
#print axioms URMBitRun.Graph.Selector.pass
#print axioms URMBitRun.Graph.Selector.absent
#print axioms URMBitRun.Graph.Selector.move
#print axioms URMBitRun.Graph.Selector.selected

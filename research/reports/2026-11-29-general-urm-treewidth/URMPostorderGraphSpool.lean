import URMPostorderGraphScatter

/-!
Turn both input files. A live name has two reversed copies, with
different tags. One copy sends undeleted names to the sides. The other
puts the extra deletions in front, followed in the scan by the initial
deletions. There is no search for an individual name.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Spool
open Links (Tape)
open Scatter (Tag Mask)

def all : Mask := ⟨true,true,true⟩
def skip : Mask := ⟨false,false,false⟩
def cut : Tag := ⟨true,all⟩
def extra (a : Bool × Bool) : Tag := ⟨true,if a.1 then all else skip⟩
def side (h : Bool) (a : Bool × Bool) : Tag :=
  ⟨h,if a.1 then skip else ⟨h,a.2,!a.2⟩⟩

inductive Mode where
  | load | more | restore | debit | border | inside | gone | live | done
  deriving DecidableEq

structure State where
  pc : Mode
  k : Nat
  spent : Nat
  q : Nat
  z : Nat
  n : Nat
  bits : Tape
  gone : Tape
  live : Tape
  first : List Tag
  last : List Tag
  a : Tape
  b : Tape
  deriving DecidableEq

def start (k z : Nat) (g : Tape) (n : Nat) (i bits : Tape) : State :=
  ⟨.load,k,0,0,z,n,bits,g,i,[],[],[],[]⟩

def finish (k : Nat) (first last : List Tag) (a b : Tape) : State :=
  ⟨.done,k,0,0,0,0,[],[],[],first,last,a,b⟩

def step (s : State) : Option State :=
  match s.pc with
  | .load => match s.k with
    | 0 => some {s with pc := .restore, q := s.q+1}
    | k+1 => some {s with pc := .more, k := k, spent := s.spent+1, q := s.q+1}
  | .more => some {s with pc := .load, q := s.q+1}
  | .restore => match s.spent with
    | 0 => some {s with pc := .debit}
    | n+1 => some {s with spent := n, k := s.k+1, q := s.q+1}
  | .debit => match s.z,s.q with
    | 0,_ => some {s with pc := .border}
    | z+1,q+1 => some {s with z := z, q := q, last := cut::s.last}
    | _,_ => none
  | .border => match s.q,s.n,s.bits with
    | 0,_,_ => some {s with pc := .inside}
    | q+1,n+1,x::xs => some {s with
        q := q, n := n, bits := xs, first := side true x::s.first, last := extra x::s.last}
    | _,_,_ => none
  | .inside => match s.n,s.bits with
    | 0,[] => some {s with pc := .gone}
    | n+1,x::xs => some {s with
        n := n, bits := xs, first := side false x::s.first, last := extra x::s.last}
    | _,_ => none
  | .gone => match s.gone with
    | [] => some {s with pc := .live}
    | x::xs => some {s with gone := xs, b := x::s.b}
  | .live => match s.live with
    | [] => some {s with pc := .done}
    | x::xs => some {s with live := xs, a := x::s.a, b := x::s.b}
  | .done => none

/-- Include storage reserved for the later scatter passes. -/
def credit (s : State) :=
  s.k+s.spent+s.q+6*(s.z+s.gone.length+s.first.length+s.last.length+s.a.length+s.b.length)+
  10*s.n+2*s.bits.length+12*s.live.length+4+match s.pc with
    | .load => 3*s.k+s.spent+1
    | .more => 3*s.k+s.spent+2
    | .restore => s.spent
    | _ => 0

theorem conserve (s t : State) (e : step s = some t) : credit t ≤ credit s := by
  obtain ⟨pc,k,w,q,z,n,v,g,i,r,u,a,b⟩ := s
  cases pc <;> simp only [step] at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq, reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp [credit, *] <;> omega)

variable (g i : Tape)

private theorem load (k w q z n : Nat) (v : Tape) :
    Run step ⟨.load,k,w,q,z,n,v,g,i,[],[],[],[]⟩ (2*k+1)
      ⟨.restore,0,w+k,q+2*k+1,z,n,v,g,i,[],[],[],[]⟩ := by
  induction k generalizing w q with
  | zero => exact .one rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega,show w+(k+1) = w+1+k by omega,
      show q+(2*k+2) = q+2+2*k by omega]
    exact .next rfl (.next rfl (ih _ _))

private theorem restore (k w q z n : Nat) (v : Tape) :
    Run step ⟨.restore,k,w,q,z,n,v,g,i,[],[],[],[]⟩ (w+1)
      ⟨.debit,k+w,0,q+w,z,n,v,g,i,[],[],[],[]⟩ := by
  induction w generalizing k q with
  | zero => exact .one rfl
  | succ w ih =>
    rw [show k+(w+1) = k+1+w by omega,show q+(w+1) = q+1+w by omega]
    exact .next rfl (ih _ _)

private theorem debit (k z q n : Nat) (v : Tape) (u : List Tag) :
    Run step ⟨.debit,k,0,q+z,z,n,v,g,i,[],u,[],[]⟩ (z+1)
      ⟨.border,k,0,q,0,n,v,g,i,[],List.replicate z cut ++ u,[],[]⟩ := by
  induction z generalizing u with
  | zero => exact .one rfl
  | succ z ih =>
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

private theorem border (k : Nat) (x y : Tape) (r u : List Tag) :
    Run step ⟨.border,k,0,x.length,0,x.length+y.length,x++y,g,i,r,u,[],[]⟩ (x.length+1)
      ⟨.inside,k,0,0,0,y.length,y,g,i,(x.map (side true)).reverse ++ r,
        (x.map extra).reverse ++ u,[],[]⟩ := by
  induction x generalizing r u with
  | nil => rw [List.length_nil,Nat.zero_add]; exact .one rfl
  | cons a x ih =>
    simp only [List.length_cons,Nat.succ_add,List.map_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    exact .next rfl (ih _ _)

private theorem inside (k : Nat) (y : Tape) (r u : List Tag) :
    Run step ⟨.inside,k,0,0,0,y.length,y,g,i,r,u,[],[]⟩ (y.length+1)
      ⟨.gone,k,0,0,0,0,[],g,i,(y.map (side false)).reverse ++ r,
        (y.map extra).reverse ++ u,[],[]⟩ := by
  induction y generalizing r u with
  | nil => exact .one rfl
  | cons a y ih =>
    simp only [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _ _)

private theorem gone (k : Nat) (r u : List Tag) (b : Tape) :
    Run step ⟨.gone,k,0,0,0,0,[],g,i,r,u,[],b⟩ (g.length+1)
      ⟨.live,k,0,0,0,0,[],[],i,r,u,[],g.reverse ++ b⟩ := by
  induction g generalizing b with
  | nil => exact .one rfl
  | cons x g ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact .next rfl (ih _)

private theorem live (k : Nat) (r u : List Tag) (a b : Tape) :
    Run step ⟨.live,k,0,0,0,0,[],[],i,r,u,a,b⟩ (i.length+1)
      (finish k r u (i.reverse ++ a) (i.reverse ++ b)) := by
  induction i generalizing a b with
  | nil => exact .one rfl
  | cons x i ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.append_assoc,
      List.singleton_append,List.length_cons]
    exact .next rfl (ih _ _)

def time (k z n g i : Nat) := 3*k+z+n+g+i+7

theorem pass (k z : Nat) (x y : Tape) (len : x.length+z = 3*k+1) :
    Run step (start k z g (x.length+y.length) i (x++y))
      (time k z (x.length+y.length) g.length i.length)
      (finish k ((y.map (side false)).reverse ++ (x.map (side true)).reverse)
        (((x++y).map extra).reverse ++ List.replicate z cut)
        i.reverse (i.reverse ++ g.reverse)) := by
  let n := x.length+y.length
  let v := x++y
  let zt := List.replicate z cut
  let r := (y.map (side false)).reverse ++ (x.map (side true)).reverse
  let u := (y.map extra).reverse ++ ((x.map extra).reverse ++ zt)
  have a := load g i k 0 0 z n v
  have b := restore g i 0 k (2*k+1) z n v
  have c := debit g i k z x.length n v []
  have d := border g i k x y [] zt
  have e := inside g i k y (x.map (side true)).reverse ((x.map extra).reverse ++ zt)
  have f := gone g i k r u []
  have l := live i k r u [] g.reverse
  simp only [Nat.zero_add,List.append_nil] at a b c d f l
  rw [show 2*k+1+k = x.length+z by omega] at b
  have run := (((((a.append b).append c).append d).append e).append f).append l
  rw [List.map_append,List.reverse_append,List.append_assoc]
  unfold time
  refine (show ∀ {m l s t}, Run step s m t → m = l → Run step s l t from
    fun h e => e ▸ h) run ?_
  omega

end URMBitRun.Graph.Spool

#print axioms URMBitRun.Graph.Spool.step
#print axioms URMBitRun.Graph.Spool.credit
#print axioms URMBitRun.Graph.Spool.conserve
#print axioms URMBitRun.Graph.Spool.pass

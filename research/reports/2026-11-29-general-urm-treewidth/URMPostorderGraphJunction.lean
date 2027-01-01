import URMPostorderGraphSelector
import URMPostorderGraphSupport

/-!
Build a junction directory on counted name tapes. The candidates
are the distinct endpoints of the whole subtree. Read the parent and
both child directories with the same selector, then filter the
candidates in their original order. The three reference tapes survive.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Junction
open Probe (Tape)
open Trial (Word)
open URMSeparator
variable {p w : Nat}

def choose (d l r : Bool) := !d || (!l && !r)

def keep (d l r : List (BitVec p)) (x : BitVec p) :=
  choose (decide (x ∉ d)) (decide (x ∉ l)) (decide (x ∉ r))

def retain (xs d l r : List (BitVec p)) := xs.filter (keep d l r)

namespace Filter

inductive Mode where
  | row | copy (k : Bool) | reset | turn | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  todo : Nat
  count : Nat
  clock : Nat
  spent : Nat
  src : Tape
  back : Tape
  parent : Word
  left : Word
  right : Word
  deriving DecidableEq, Repr

def step (s : State) : Option State :=
  match s.pc with
  | .row => match s.todo,s.parent,s.left,s.right with
    | 0,[],[],[] => some {s with pc := .turn}
    | m+1,d::ds,l::ls,r::rs =>
      let k := choose d l r
      some {s with pc := .copy k, todo := m, count := if k then s.count+1 else s.count,
                   parent := ds, left := ls, right := rs}
    | _,_,_,_ => none
  | .copy k => match s.clock,s.src with
    | 0,_ => some {s with pc := .reset}
    | i+1,b::bs => some {s with clock := i, spent := s.spent+1, src := bs,
                                 back := if k then b::s.back else s.back}
    | _,_ => none
  | .reset => match s.spent with
    | i+1 => some {s with clock := s.clock+1, spent := i}
    | 0 => some {s with pc := .row}
  | .turn => match s.back with
    | b::bs => some {s with src := b::s.src, back := bs}
    | [] => some {s with pc := .done}
  | .done => none

def cells (s : State) := s.todo+s.count+s.clock+s.spent+
    2*(s.src.length+s.back.length)+s.parent.length+s.left.length+s.right.length+3

theorem conserve (s z : State) (e : step s = some z) : cells z ≤ cells s := by
  simp only [step] at e
  split at e <;> repeat' split at e
  all_goals try contradiction
  all_goals
    cases e
    simp only [cells, *,List.length_cons,List.length_nil]
    first | omega | (split <;> try simp only [List.length_cons]) <;> omega

def start (xs d l r : List (BitVec p)) : State :=
  ⟨.row,xs.length,0,p,0,Dict.file xs,[],Selector.flags xs d,Selector.flags xs l,
    Selector.flags xs r⟩

def finish (ys : List (BitVec p)) : State :=
  ⟨.done,0,ys.length,p,0,Dict.file ys,[],[],[],[]⟩

def time (p n k : Nat) := n*(2*p+3)+k*p+2
def space (p n : Nat) := 4*n+p+2*(n*p)+3

private theorem copy (k : Bool) (m n j : Nat) (u x y : Tape) (d l r : Word) :
    Run step ⟨.copy k,m,n,u.length,j,u++x,y,d,l,r⟩ (u.length+1)
      ⟨.reset,m,n,0,j+u.length,x,if k then u.reverse++y else y,d,l,r⟩ := by
  induction u generalizing j y with
  | nil => cases k <;> exact .one rfl
  | cons b u ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      show j+(u.length+1) = j+1+u.length by omega]
    cases k <;> exact .next rfl (ih _ _)

private theorem reset (m n c j : Nat) (x y : Tape) (d l r : Word) :
    Run step ⟨.reset,m,n,c,j,x,y,d,l,r⟩ (j+1) ⟨.row,m,n,c+j,0,x,y,d,l,r⟩ := by
  induction j generalizing c with
  | zero => exact .one rfl
  | succ j ih =>
    rw [show c+(j+1) = c+1+j by omega]
    exact .next rfl (ih _)

private theorem one (m n : Nat) (u : BitVec p) (x y : Tape) (a b c : Bool) (d l r : Word) :
    let k := choose a b c
    Run step ⟨.row,m+1,n,p,0,Dict.entry u++x,y,a::d,b::l,c::r⟩ (2*p+3)
      ⟨.row,m,if k then n+1 else n,p,0,x,if k then (Dict.entry u).reverse++y else y,d,l,r⟩ := by
  intro k
  let j := if k then n+1 else n
  have s := copy k m j 0 (Dict.entry u) x y d l r
  have t := reset m j 0 p x (if k then (Dict.entry u).reverse++y else y) d l r
  simp only [Dict.length_entry,Nat.zero_add] at s t
  rw [show 2*p+3 = p+1+(p+1)+1 by omega]
  exact .next rfl (s.append t)

private theorem scan (xs d l r : List (BitVec p)) (n : Nat) (y : Tape) :
    Run step {start xs d l r with count := n, back := y} (xs.length*(2*p+3))
      ⟨.row,0,n+(retain xs d l r).length,p,0,[],(Dict.file (retain xs d l r)).reverse++y,
        [],[],[]⟩ := by
  induction xs generalizing n y with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact .nil _
  | cons u xs ih =>
    have a := one xs.length n u (Dict.file xs) y (decide (u ∉ d)) (decide (u ∉ l))
      (decide (u ∉ r)) (Selector.flags xs d) (Selector.flags xs l) (Selector.flags xs r)
    have e (vs : List (BitVec p)) : Dict.file (u::vs) = Dict.entry u++Dict.file vs :=
      List.flatMap_cons
    have f : retain (u::xs) d l r =
        if keep d l r u then u::retain xs d l r else retain xs d l r := List.filter_cons
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ (2*p+3),f]
    dsimp only at a
    change Run step _ _ ⟨.row,_,if keep d l r u then _ else _,_,_,_,
      if keep d l r u then _ else _,_,_,_⟩ at a
    cases h : keep d l r u
    · rw [h] at a
      exact a.append (ih n y)
    · rw [h] at a
      simp only [ite_true,e,List.reverse_append,List.append_assoc,List.length_cons,
        show n+((retain xs d l r).length+1) = n+1+(retain xs d l r).length by omega]
      exact a.append (ih (n+1) ((Dict.entry u).reverse++y))

private theorem turn (n p : Nat) (x y : Tape) :
    Run step ⟨.turn,0,n,p,0,x,y,[],[],[]⟩ (y.length+1)
      ⟨.done,0,n,p,0,y.reverse++x,[],[],[],[]⟩ := by
  induction y generalizing x with
  | nil => exact .one rfl
  | cons b y ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .next rfl (ih _)

theorem pass (xs d l r : List (BitVec p)) :
    let ys := retain xs d l r
    Span step cells (space p xs.length) (start xs d l r)
      (time p xs.length ys.length) (finish ys) := by
  intro ys
  have a := scan xs d l r 0 []
  have b := turn ys.length p [] (Dict.file ys).reverse
  simp only [Nat.zero_add,List.append_nil,List.length_reverse,List.reverse_reverse,
    Dict.length_file] at a b
  have bound {x z : State} {i : Nat} (h : Run step x i z) (le : cells x ≤ space p xs.length) :
      Span step cells (space p xs.length) x i z := by
    induction h with
    | nil => exact .stop le
    | next e _ ih => exact .next le e (ih (Nat.le_trans (conserve _ _ e) le))
  rw [show time p xs.length ys.length = xs.length*(2*p+3)+(ys.length*p+1+1) by
    unfold time; omega]
  exact bound (a.append (.next rfl b)) (by
    simp only [cells,space,start,Selector.flags,List.length_map,Dict.length_file,List.length_nil]
    omega)

end Filter

structure Bank where
  count : Nat
  bits : Tape
  deriving DecidableEq, Repr

def Bank.size (b : Bank) := b.count+2*b.bits.length

def bank (xs : List (BitVec p)) : Bank := ⟨xs.length,Dict.file xs⟩

def parked (s : Selector.State) : Bank := ⟨s.probe.todo,s.probe.input⟩

def again (s : Selector.State) (u : Bank) : Selector.State :=
  ⟨.turn,s.todo,0,s.clock,0,s.src,[],Probe.start u.count [] u.bits,[]⟩

inductive State where
  | parent (l r : Bank) (s : Selector.State)
  | left (d r : Bank) (a : Word) (s : Selector.State)
  | right (d l : Bank) (a b : Word) (s : Selector.State)
  | filter (d l r : Bank) (s : Filter.State)
  deriving DecidableEq, Repr

def step : State → Option State
  | .parent l r s => match Selector.step s with
    | some z => some (.parent l r z)
    | none => if s.pc = .done then some (.left (parked s) r s.out (again s l)) else none
  | .left d r a s => match Selector.step s with
    | some z => some (.left d r a z)
    | none => if s.pc = .done then some (.right d (parked s) a s.out (again s r)) else none
  | .right d l a b s => match Selector.step s with
    | some z => some (.right d l a b z)
    | none => if s.pc = .done then
        some (.filter d l (parked s) ⟨.row,s.todo,0,s.clock,0,s.src,[],a,b,s.out⟩)
      else none
  | .filter d l r s => (Filter.step s).map (.filter d l r)

def cells : State → Nat
  | .parent l r s => l.size+r.size+Selector.credit s+2
  | .left d r a s => d.size+r.size+a.length+Selector.credit s+2
  | .right d l a b s => d.size+l.size+a.length+b.length+Selector.credit s+2
  | .filter d l r s => d.size+l.size+r.size+Filter.cells s+2

def start (xs d l r : List (BitVec p)) :=
  State.parent (bank l) (bank r) (Selector.start xs d)

def finish (ys d l r : List (BitVec p)) :=
  State.filter (bank d) (bank l) (bank r) (Filter.finish ys)

def time (p n d l r k : Nat) :=
  Selector.time p n d+Selector.time p n l+Selector.time p n r+Filter.time p n k+3

def space (p n d l r : Nat) :=
  Selector.space p n d+Selector.space p n l+Selector.space p n r+Filter.space p n+2

private theorem fits (n : Nat) (xs : List (BitVec p)) :
    (bank xs).size+n ≤ Selector.space p n xs.length := by
  simp only [bank,Bank.size,Dict.length_file,Selector.space]
  omega

private theorem last {s z : State} {n K : Nat} (h : Span step cells K s n z) : cells z ≤ K :=
  h.bound h.run (Nat.le_refl _)

theorem pass (xs d l r : List (BitVec p)) :
    let ys := retain xs d l r
    Span step cells (space p xs.length d.length l.length r.length)
      (start xs d l r) (time p xs.length d.length l.length r.length ys.length)
      (finish ys d l r) := by
  intro ys
  let K := space p xs.length d.length l.length r.length
  have pd := fits xs.length d
  have pl := fits xs.length l
  have pr := fits xs.length r
  let a := Selector.flags xs d
  let b := Selector.flags xs l
  have la : a.length = xs.length := List.length_map _
  have lb : b.length = xs.length := List.length_map _
  have first := (Selector.pass xs d).lift (g := step) (space := cells) (limit := K)
    (State.parent (bank l) (bank r)) (by intro s h; simp only [cells,K,space]; omega)
    (by intro s z e; simp only [step,e])
  have second := (Selector.pass xs l).lift (g := step) (space := cells) (limit := K)
    (State.left (bank d) (bank r) a) (by intro s h; simp only [cells,K,space]; omega)
    (by intro s z e; simp only [step,e])
  have third := (Selector.pass xs r).lift (g := step) (space := cells) (limit := K)
    (State.right (bank d) (bank l) a b) (by intro s h; simp only [cells,K,space]; omega)
    (by intro s z e; simp only [step,e])
  have final := (Filter.pass xs d l r).lift (g := step) (space := cells) (limit := K)
    (State.filter (bank d) (bank l) (bank r)) (by intro s h; simp only [cells,K,space]; omega)
    (by intro s z e; simp only [step,e,Option.map_some])
  rw [show time p xs.length d.length l.length r.length ys.length =
      Selector.time p xs.length d.length+
        (Selector.time p xs.length l.length+
          (Selector.time p xs.length r.length+(Filter.time p xs.length ys.length+1)+1)+1) by
    unfold time; omega]
  exact first.append (.next (last first) rfl (second.append (.next (last second) rfl
    (third.append (.next (last third) rfl final)))))

/-- Filtering before or after last-occurrence deduplication gives
the same list, not just the same set of labels. -/
theorem distinct_filter (xs : List Nat) (f : Nat → Bool) :
    Shape.distinct (xs.filter f) = (Shape.distinct xs).filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ Shape.distinct xs <;> cases hf : f x <;>
      simp [Shape.distinct,ih,h,List.mem_filter,hf]

theorem ordered (xs d l r : List (BitVec p)) :
    (retain xs d l r).map BitVec.toNat =
      (xs.map BitVec.toNat).filter fun x => decide
        (x ∈ d.map BitVec.toNat ∨ x ∈ l.map BitVec.toNat ∧ x ∈ r.map BitVec.toNat) := by
  unfold retain
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : keep d l r x = decide
        (x.toNat ∈ d.map BitVec.toNat ∨ x.toNat ∈ l.map BitVec.toNat ∧
          x.toNat ∈ r.map BitVec.toNat) := by
      apply Bool.eq_iff_iff.mpr
      have h (vs : List (BitVec p)) : x.toNat ∈ vs.map BitVec.toNat ↔ x ∈ vs := by
        simp [List.mem_map,BitVec.toNat_inj]
      simp [keep,choose,h]
    simp only [List.map_cons,List.filter_cons,eq]
    split <;> simp only [List.map_cons,ih]

/-- The whole subtree and its two children supply the counted
directories returned by Labels.build. The parent may be any
counted directory. -/
theorem junction (d : List (BitVec p)) (a b : Shape (Row p w)) :
    let xs := Labels.labels (a.rows++b.rows)
    let l := Labels.labels a.rows
    let r := Labels.labels b.rows
    let ys := retain xs d l r
    let j := Shape.junction (d.map BitVec.toNat) (a.verts names) (b.verts names)
    ys.map BitVec.toNat = j ∧
      Span step cells (space p xs.length d.length l.length r.length)
        (start xs d l r) (time p xs.length d.length l.length r.length j.length)
        (finish ys d l r) ∧ step (finish ys d l r) = none := by
  intro xs l r ys j
  have eq : ys.map BitVec.toNat = j := by
    unfold ys xs l r j
    rw [ordered,Labels.eq_labels,Labels.eq_labels,Labels.eq_labels]
    simp only [Build.labels,List.flatMap_append,Shape.junction,Shape.verts,
      distinct_filter,Shape.distinct_mem]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩
  refine ⟨eq,?_,rfl⟩
  rw [← eq,List.length_map]
  exact pass xs d l r

end URMBitRun.Graph.Junction

#print axioms URMBitRun.Graph.Junction.Filter.step
#print axioms URMBitRun.Graph.Junction.Filter.conserve
#print axioms URMBitRun.Graph.Junction.Filter.pass
#print axioms URMBitRun.Graph.Junction.step
#print axioms URMBitRun.Graph.Junction.pass
#print axioms URMBitRun.Graph.Junction.distinct_filter
#print axioms URMBitRun.Graph.Junction.ordered
#print axioms URMBitRun.Graph.Junction.junction

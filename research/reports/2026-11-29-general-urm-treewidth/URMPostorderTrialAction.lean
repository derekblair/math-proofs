import URMPostorderTrialFacts
import URMPostorderTrialReuse

/-!
A concrete client for the two operand readers. It classifies the
proposal and retains the close bit. This is the prefix of an edge
worker, before a possible forest scan or insertion. The logical
description of the left rows is used only in the specification.
-/
namespace URMBitRun.Trial.Action
open Reuse

structure Layout where
  a : Nat
  b : Nat
  r : Nat
  required : Bool
  allowed : Bool
  deriving DecidableEq, Repr

structure Reg where
  cursor : Row.State
  required : Bool
  allowed : Bool
  high : Bool
  last : Edge.Action
  close : Bool
  deriving DecidableEq, Repr

def ready (c : Layout) (v : Edge.Action) (z : Bool) : Reg :=
  ⟨Row.start c.a c.b c.r [],c.required,c.allowed,false,v,z⟩

def bits (s : Reg) := Row.cells s.cursor + 6

def allowance (c : Layout) := c.a+c.b+c.r+13

def flags (s : Reg) : Edge.Flags :=
  ⟨true,s.required,s.allowed,s.cursor.active,s.cursor.free,s.cursor.equal⟩

/-- The data field of the cursor names the left operand stack. Store
it only in the request, even on intermediate steps. -/
def splitRow (q : Request) (s : Reg) (r : Row.State) : Request × Reg :=
  ({q with left := some r.data},{s with cursor := {r with data := []}})

def step : Client Reg := fun (q,s) =>
  if s.high then match q.proposal with
    | [] => some (q,{s with high := false})
    | b::bs => some ({q with proposal := bs},{s with last := if b then .vacant else s.last})
  else match q.proposal with
    | [] => none
    | b::bs => match q.left,q.right with
      | some x,some _ =>
        if s.cursor.pc = .done then
          let t := {s.cursor with pc := .skip, active := true, free := true, equal := true}
          some ({q with proposal := bs},⟨t,s.required,s.allowed,true,Edge.first (flags s) b,q.close⟩)
        else (Row.step {s.cursor with data := x}).map (splitRow q s)
      | _,_ => some ({q with proposal := bs},{s with high := true, last := .vacant, close := q.close})

def Fits (c : Layout) (d : Row.Fields) (x : Word) :=
  d.row = x ∧ d.pre.length = c.a ∧ d.gap.length = c.b ∧ d.rank.length = c.r ∧
    d.rank.length = d.second.length

def facts (c : Layout) (d : Row.Fields) : Edge.Flags :=
  ⟨true,c.required,c.allowed,d.active && d.other,!d.covered && !d.taken,decide (d.rank = d.second)⟩

def result (c : Layout) (describe : Word → Row.Fields) (q : Request) :=
  match q.left,q.right with
  | some x,some _ => Edge.classify (facts c (describe x)) (value q.proposal) 0
  | _,_ => Edge.Action.vacant

def act (c : Layout) (describe : Word → Row.Fields) (q : Request) (_ : Reg) :=
  ready c (result c describe q) q.close

def good (c : Layout) (s : Reg) := ∃ v z, s = ready c v z

def cost (c : Layout) (h : Nat) := Row.time c.a c.b c.r+h+1

theorem ready_size (c : Layout) (v : Edge.Action) (z : Bool) :
    bits (ready c v z) = allowance c := by
  simp [bits,ready,Row.cells,Row.start,allowance]

private theorem high (c : Layout) (l r : Option Word) (p : Word) (v : Edge.Action) (z : Bool)
    {cap : Nat} (le : rows l r + p.length + allowance c ≤ cap) :
    Span step (localBits bits) cap
      (⟨l,r,p,z⟩,{ready c v z with high := true}) (p.length+1)
      (⟨l,r,[],z⟩,ready c (if value p = 0 then v else .vacant) z) := by
  have sz (a : Edge.Action) : bits {ready c a z with high := true} = allowance c :=
    ready_size c a z
  induction p generalizing v with
  | nil =>
    simp only [value,ite_true]
    exact .next (by rw [localBits,sz]; exact le) rfl (.stop (by
      change rows l r + 0 + bits (ready c v z) ≤ cap
      rw [ready_size]; exact le))
  | cons b p ih =>
    have eq : (if value (b::p) = 0 then v else .vacant) =
        (if value p = 0 then (if b then .vacant else v) else .vacant) := by
      cases b <;> simp [value,Nat.mul_eq_zero]
    rw [eq]
    exact .next (by rw [localBits,sz]; exact le) rfl
      (ih (if b then .vacant else v) (by rw [List.length_cons] at le; omega))

private theorem classify (f : Edge.Flags) (b : Bool) (p : Word) :
    Edge.classify f (value (b::p)) 0 =
      if value p = 0 then Edge.first f b else .vacant := by
  by_cases h : value p = 0
  · cases b <;> simp [Edge.classify,Edge.first,value,h,Bool.and_eq_true,and_assoc]
  · have nz : value (b::p) ≠ 0 := by rw [value]; omega
    have ne : value (b::p) ≠ 1 := by rw [value]; omega
    simp [Edge.classify,h,nz,ne]

private theorem hit (c : Layout) (x y : Word) (b : Bool) (p : Word) (z : Bool)
    (v : Edge.Action) (old : Bool) (d : Row.Fields) (fit : Fits c d x) {cap : Nat}
    (le : rows (some x) (some y)+(b::p).length+allowance c ≤ cap) :
    Span step (localBits bits) cap (⟨some x,some y,b::p,z⟩,ready c v old)
      (cost c (b::p).length)
      (⟨some x,some y,[],z⟩,ready c (Edge.classify (facts c d) (value (b::p)) 0) z) := by
  obtain ⟨rfl,ha,hb,hr,len⟩ := fit
  let q : Request := ⟨some d.row,some y,b::p,z⟩
  let s := ready c v old
  have scan := (Row.bounded d len).lift (g := step) (space := localBits bits) (limit := cap)
    (splitRow q s) (by
      intro r hr'
      simp only [localBits,rows,Option.getD_some,splitRow,bits,Row.cells,List.length_nil,q]
      simp only [rows,Option.getD_some,allowance,List.length_cons] at le
      simp only [Row.cells,Row.space,ha,hb,hr] at hr'
      rw [List.length_cons]; omega) (by
      intro r t e
      have ne : r.pc ≠ .done := by intro he; simp [Row.step,he] at e
      simp [step,splitRow,q,s,ready,ne,e])
  have first : splitRow q s d.begin = (q,s) := by
    simp [splitRow,Row.Fields.begin,Row.start,s,ready,ha,hb,hr,q]
  rw [first,ha,hb,hr] at scan
  rw [classify,cost,List.length_cons,show Row.time c.a c.b c.r+(p.length+1)+1 =
      Row.time c.a c.b c.r+(p.length+1+1) by omega]
  refine scan.append (.next (scan.bound scan.run (Nat.le_refl _)) ?_
    (high c (some d.row) (some y) p (Edge.first (facts c d) b) z
      (by rw [List.length_cons] at le; omega)))
  simp [step,splitRow,Row.Fields.result,Row.finish,ready,Row.start,q,s,flags,facts,ha,hb,hr]

private theorem enough {x : Option Word} {xs : List Word}
    (ok : ∀ u, x = some u → u ∈ xs) : (x.getD []).length ≤ (Lookup.encode xs).length := by
  cases x with
  | none => exact Nat.zero_le _
  | some u =>
    obtain ⟨ys,zs,eq⟩ := List.append_of_mem (ok u rfl)
    rw [eq,Lookup.encode,List.flatMap_append,List.flatMap_cons]
    simp only [Option.getD_some,Lookup.frame,List.length_append,List.length_map,List.length_reverse]
    omega

theorem contract (c : Layout) (describe : Word → Row.Fields) (xs ys : List Word) {h : Nat}
    (pos : 0 < h) (fit : ∀ x ∈ xs, Fits c (describe x) x) :
    Contract step bits xs ys h (allowance c) (cost c h) (good c) (act c describe) := by
  constructor
  · rintro _ ⟨v,z,rfl⟩; simp [ready_size]
  · rintro ⟨l,r,p,z⟩ ⟨hl,hr,len⟩ _ ⟨v,old,rfl⟩
    change p.length = h at len
    subst h
    have small : rows l r ≤ volume xs ys := Nat.add_le_add (enough hl) (enough hr)
    refine ⟨⟨_,_,rfl⟩,?_⟩
    cases p with
    | nil => exact False.elim (Nat.lt_irrefl _ pos)
    | cons b p =>
      have le := Nat.add_le_add_right (Nat.add_le_add_right small (b::p).length) (allowance c)
      let cap := volume xs ys + (b::p).length + allowance c
      have first : localBits bits (⟨l,r,b::p,z⟩,ready c v old) ≤ cap := by
        simp only [localBits,ready_size]; exact le
      have miss := high c l r p .vacant z (cap := cap) (by
        unfold cap; rw [List.length_cons]; omega)
      simp only [ite_self] at miss
      have quick : p.length+1+1 ≤ cost c (b::p).length := by
        rw [cost,List.length_cons]; omega
      cases l with
      | none =>
        exact ⟨_,⟨none,r,[],z⟩,quick,Nat.zero_le _,small,.next first rfl miss,rfl⟩
      | some x =>
        cases r with
        | none =>
          exact ⟨_,⟨some x,none,[],z⟩,quick,Nat.zero_le _,small,.next first rfl miss,rfl⟩
        | some y =>
          exact ⟨_,⟨some x,some y,[],z⟩,Nat.le_refl _,Nat.zero_le _,small,
            hit c x y b p z v old _ (fit x (hl x rfl)) le,rfl⟩

/-- The address gate and both table scans now feed the classifier.
No flag except the two masks is supplied by the job. This service
observes actions and close bits, without executing the actions. -/
theorem service (c : Layout) (describe : Word → Row.Fields) (xs ys : List Word)
    (j h : Nat) (pos : 0 < h) (fit : ∀ x ∈ xs, Fits c (describe x) x) :
    let a := j+(j+h)
    Service (dispatch step) (Gate.size (size bits)) a
      (2*a+3+Reuse.allowance xs ys (allowance c))
      (3*a+3+overhead xs ys j (cost c h)) (valid j h xs ys (good c))
      (applyRequest j h xs ys (act c describe)) :=
  Reuse.service j (contract c describe xs ys pos fit)

end URMBitRun.Trial.Action

#print axioms URMBitRun.Trial.Action.step
#print axioms URMBitRun.Trial.Action.ready_size
#print axioms URMBitRun.Trial.Action.contract
#print axioms URMBitRun.Trial.Action.service

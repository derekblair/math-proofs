import URMPostorderGraphFullScore
import URMPostorderGraphRipple

/-!
Expose the two score words before addition at the selected ordinal.
A join uses the child scores directly because its local weight is zero.
Neither the ordinal nor the table indices have to be occupied.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Operands
open Trial Script
variable {t R : Nat}

abbrev Pair (t R : Nat) := BitVec (Compact.size t) × BitVec R × BitVec R

def rows (room : Compact.Room t) (R : Nat) : Cmd t → Word → Word → List (Pair t R)
  | .leaf,_,_ => [(Bitmap.center t,0,0)]
  | .one u,x,_ =>
    match Ordinal.decode (Bitmap.format room (Nat.le_refl R)) x with
    | some l => ((Bitmap.packed t R).unary u l.1).map fun z => (z.1,l.2,z.2)
    | none => []
  | .join,x,y =>
    match Ordinal.decode (Bitmap.format room (Nat.le_refl R)) x,
        Ordinal.decode (Bitmap.format room (Nat.le_refl R)) y with
    | some l,some r => ((Bitmap.packed t R).join l.1 r.1).map fun z => (z.1,l.2,r.2)
    | _,_ => []

def add (z : Pair t R) := (z.1,z.2.1+z.2.2)

theorem ordered (room : Compact.Room t) (R : Nat) (c : Cmd t) (x y : Word) :
    (rows room R c x y).map add =
      Ordinal.entries (Bitmap.format room (Nat.le_refl R)) (Bitmap.packed t R) c x y := by
  cases c with
  | leaf =>
    change [(Bitmap.center t,(0 : BitVec R)+0)] = [(Bitmap.center t,0)]
    exact congrArg (fun z : BitVec R => [(Bitmap.center t,z)]) (BitVec.add_zero 0)
  | one u =>
    rw [rows,Ordinal.entries]
    cases Ordinal.decode (Bitmap.format room (Nat.le_refl R)) x with
    | none => rfl
    | some l =>
      simp only [List.map_map,Function.comp_def,add,Option.map_some,Option.getD_some,
        Typed.single,Typed.scale,Bitmap.packed]
  | join =>
    rw [rows,Ordinal.entries]
    cases Ordinal.decode (Bitmap.format room (Nat.le_refl R)) x with
    | none => rfl
    | some l =>
      cases Ordinal.decode (Bitmap.format room (Nat.le_refl R)) y with
      | none => rfl
      | some r =>
        simp only [Typed.pair,Typed.scale,Bitmap.packed,Profiles.join]
        split <;> simp [add,Bitmap.store]

def raw (room : Compact.Room t) (R : Nat) : Keyed.Branch t (Width.key (t+1)) :=
  fun c x y i => (rows room R c x y)[i]?.map fun z =>
    (Bitmap.label (t := t) (Width.key (t+1)) z.1,word z.2.1 ++ word z.2.2)

def family (R : Nat) : Uniform.Family := fun t =>
  if h : Compact.size t ≤ Width.key (t+1) then raw h R else fun _ _ _ _ => none

theorem implemented (room : Compact.Room t) (R : Nat) :
    Uniform.Implements (Uniform.compile (family R)) (raw room R) := by
  have eq : family R t = raw room R := dite_eq_left room
  rw [← eq]
  exact Uniform.compiled _ _

def Paired (R : Nat) {j : Nat} (a b : Option (Keyed.Entry j)) : Prop :=
  (a = none ∧ b = none) ∨ ∃ (k : BitVec j) (x y : BitVec R),
    a = some (k,word x ++ word y) ∧ b = some (k,word (x+y))

theorem atIndex (room : Compact.Room t) (R : Nat) (c : Cmd t) (x y : Word) (i : Nat) :
    Paired R (raw room R c x y i) (Bitmap.offer room (Nat.le_refl R) c x y i) := by
  unfold raw Bitmap.offer Ordinal.branch
  rw [← ordered,List.getElem?_map]
  cases (rows room R c x y)[i]? with
  | none => exact .inl ⟨rfl,rfl⟩
  | some z =>
    refine .inr ⟨_,z.2.1,z.2.2,rfl,?_⟩
    simp [Typed.encode,Bitmap.codec,Bitmap.pad,add]

theorem candidate (room : Compact.Room t) (R : Nat) (e : Env t) (u : Word) :
    Paired R (Uniform.candidate (raw room R) e u)
      (Uniform.candidate (Bitmap.offer room (Nat.le_refl R)) e u) := by
  simp only [Uniform.candidate,grid,atRow]
  let H := 2^Width.proposal (t+1)
  let M := 2^Width.key (t+1) * H
  generalize (args e).1[value u / M]? = a
  generalize (args e).2.1[value u % M / H]? = b
  cases a with
  | none => exact .inl ⟨rfl,rfl⟩
  | some l =>
    cases b with
    | none => exact .inl ⟨rfl,rfl⟩
    | some r => exact atIndex room R _ l r _

theorem lookup (room : Compact.Room t) (R : Nat) (e : Env t) (u : Word)
    (len : u.length = Width.total (t+1)) :
    let f := Fields.read (Width.key (t+1)) (Width.proposal (t+1)) u
    let a := Lookup.result (args e).1 (args e).2.1 f
    Paired R ((Lookup.output a.1).bind fun l => (Lookup.output a.2).bind fun r =>
      raw room R (e.1.headD .leaf) l r (value f.proposal))
      (Uniform.candidate (Bitmap.offer room (Nat.le_refl R)) e u) := by
  have eq := Lookup.grid_access (Width.key (t+1)) (Width.proposal (t+1))
    (args e).1 (args e).2.1 (raw room R (e.1.headD .leaf)) u len
  dsimp only at eq ⊢
  rw [eq]
  exact candidate room R e u

end URMBitRun.Graph.Operands

#print axioms URMBitRun.Graph.Operands.ordered
#print axioms URMBitRun.Graph.Operands.raw
#print axioms URMBitRun.Graph.Operands.implemented
#print axioms URMBitRun.Graph.Operands.atIndex
#print axioms URMBitRun.Graph.Operands.candidate
#print axioms URMBitRun.Graph.Operands.lookup

import URMPostorderGraphWidth

/-!
Fixed-width readers with dependent fields. Dimensions precede the
arrays whose types they determine. All decoders are executable,
including for zero fields and empty index types.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.ForestFields
variable {α β : Type} {m n w : Nat}

structure Field (α : Type) (w : Nat) where
  put : α → BitVec w
  get : BitVec w → Option α
  read : ∀ x, get (put x) = some x

namespace Field

theorem inject (a : Field α w) (x y : α) (e : a.put x = a.put y) : x = y :=
  Option.some.inj ((a.read x).symm.trans ((congrArg a.get e).trans (a.read y)))

def via (a : Field α w) (f : β → α) (g : α → β) (h : ∀ y, g (f y) = y) :
    Field β w where
  put x := a.put (f x)
  get x := (a.get x).map g
  read x := by rw [a.read,Option.map_some,h]

def pair (a : Field α m) (b : Field β n) : Field (α × β) (m+n) where
  put x := a.put x.1 ++ b.put x.2
  get x := (a.get (x.extractLsb' n m)).bind fun u =>
    (b.get (x.extractLsb' 0 n)).map (u,·)
  read x := by
    rw [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right,
      a.read,b.read,Option.bind_some,Option.map_some]

def dependent {γ : α → Type} (a : Field α m) (b : ∀ x, Field (γ x) n) :
    Field (Sigma γ) (m+n) where
  put x := a.put x.1 ++ (b x.1).put x.2
  get x := (a.get (x.extractLsb' n m)).bind fun u =>
    ((b u).get (x.extractLsb' 0 n)).map (Sigma.mk u)
  read x := by
    rw [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right,
      a.read,Option.bind_some,(b x.1).read,Option.map_some]

def widen (a : Field α m) (le : m ≤ n) : Field α n where
  put x := (a.put x).setWidth n
  get x := a.get (x.setWidth m)
  read x := by rw [BitVec.setWidth_setWidth_of_le _ le,BitVec.setWidth_eq,a.read]

def index (n w : Nat) (le : n ≤ 2^w) : Field (Fin n) w where
  put x := BitVec.ofNat w x.val
  get x := if h : x.toNat < n then some ⟨x.toNat,h⟩ else none
  read x := by
    have e : (BitVec.ofNat w x.val).toNat = x.val :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt le)
    simp [e,x.isLt]

def bit : Field Bool 1 where
  put := BitVec.ofBool
  get x := some x.msb
  read x := by cases x <;> rfl

private def cons (u : α × (Fin n → α)) : Fin (n+1) → α
  | ⟨0,_⟩ => u.1
  | ⟨i+1,h⟩ => u.2 ⟨i,Nat.lt_of_succ_lt_succ h⟩

def array (a : Field α w) : (n : Nat) → Field (Fin n → α) (n*w)
  | 0 =>
    { put := fun _ => 0
      get := fun _ => some Fin.elim0
      read := by intro x; exact congrArg some (funext fun i => Fin.elim0 i) }
  | n+1 =>
    let f := a.pair (array a n)
    let g := f.via (fun y : Fin (n+1) → α => (y 0,fun i => y i.succ)) cons
      (by intro y; funext i; rcases i with ⟨_ | _,_⟩ <;> rfl)
    g.widen (by rw [Nat.succ_mul,Nat.add_comm]; exact Nat.le_refl _)

def split (a : Field α w) (b m : Nat) :
    Field ((Fin b ⊕ Fin m) → α) (b*w+m*w) :=
  ((a.array b).pair (a.array m)).via
    (fun f => (fun i => f (.inl i),fun j => f (.inr j)))
    (fun p => Sum.elim p.1 p.2) (by intro f; funext i; cases i <;> rfl)

def vertex (b n w : Nat) (h : b+n ≤ 2^w) : Field (Fin b ⊕ Fin n) w :=
  (index _ _ h).via
    (fun v => match v with
      | .inl i => ⟨i.val,by omega⟩
      | .inr i => ⟨b+i.val,by omega⟩)
    (fun i => if lt : i.val < b then .inl ⟨i.val,lt⟩ else .inr ⟨i.val-b,by omega⟩)
    (by
      intro v
      cases v with
      | inl i => simp [i.isLt]
      | inr i => simp [Nat.not_lt.mpr (Nat.le_add_right b i.val)])

end Field
end URMBitRun.Graph.ForestFields

#print axioms URMBitRun.Graph.ForestFields.Field.inject
#print axioms URMBitRun.Graph.ForestFields.Field.dependent
#print axioms URMBitRun.Graph.ForestFields.Field.array
#print axioms URMBitRun.Graph.ForestFields.Field.vertex

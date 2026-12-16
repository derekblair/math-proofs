import MathProofs.PrescribedCDC.Closure

/-!
# Batched certificates of products with a leaf

Each group fixes the leaf mark and the relabelling of the output
witnesses. A reference names two bit positions in the transposed
register. The first position identifies the other operand, and the
second identifies a proposed representative for the product.
Packing copies their 352-bit fields into corresponding positions.
The comparison uses both fork orientations and all four positive
cut thresholds. The input reader supplies only natural numbers.
-/

namespace MarkedTreeCut.FivePalette.Register.Packed

structure Group where
  mark : ℕ
  move : ℕ
  refs : List ℕ

def Group.i (g : Group) : Marks := ⟨g.mark%5,by omega⟩
def Group.e (g : Group) : Rename :=
  let z := g.move
  let m (k : ℕ) : Marks := ⟨k%5,by omega⟩
  (((Equiv.swap 3 (m (z/125))).trans (Equiv.swap 2 (m (z/25)))).trans
    (Equiv.swap 1 (m (z/5)))).trans (Equiv.swap 0 (m z))

def src (x : ℕ) := x / 65536
def dst (x : ℕ) := x % 65536

def pack (f : ℕ → ℕ) (xs : List ℕ) : ℕ :=
  xs.foldr (fun x a =>
    let q := f x
    ((data.getD (q/256) 0 >>> (352*(q%256))) % 2^352) ||| (a <<< 352)) 0

def invFork (i : Marks) (p : Point) := map4 Rmap (p - map4 Lmap (leafPoint i))

def lower (n len : ℕ) (s : Mask) (k : ℕ) : ℕ :=
  let z := 256 + 3 * mask s
  let lo := column n z
  let mi := column n (z+1)
  let hi := column n (z+2)
  if k = 0 then stripe len else hi |||
    (if k = 1 then lo ||| mi else if k = 2 then mi else if k = 3 then lo &&& mi else 0)

def pre (i : Marks) (x : ℕ) :=
  x ^^^ (((x % 16) ^^^ ((1 <<< i.val) % 16)) <<< 4)

def componentIndex (e : Rename) (t : Bit) (u : Fin 16) :=
  nibble (component e.symm t (bits u.val))

def Positive (g : Group) (n m : ℕ) : Prop :=
  ∀ u v : Fin 16,
    let x := 16*u.val + v.val
    column n (pre g.i x) ||| column n (pre g.i (mate x)) =
      column m (16 * componentIndex g.e 0 u + componentIndex g.e 1 v)

def Dominates (g : Group) (n m : ℕ) : Prop :=
  ∀ s : Mask, ∀ k : Fin 4,
    let u := lower n g.refs.length s (k.val+1 - (Row.leaf g.i).cap s)
    let v := lower n g.refs.length (opp s) (k.val - (Row.leaf g.i).cap (opp s))
    let w := lower m g.refs.length (s ∘ g.e) (k.val+1)
    (u &&& v ||| w) = w

instance (g : Group) (n m : ℕ) : Decidable (Positive g n m) := by
  unfold Positive
  infer_instance
instance (g : Group) (n m : ℕ) : Decidable (Dominates g n m) := by
  unfold Dominates
  infer_instance

def Verified (g : Group) : Prop :=
  g.refs.length ≤ 256 ∧ (∀ x ∈ g.refs, active.testBit (src x) = true ∧ active.testBit (dst x) = true) ∧
  Positive g (pack src g.refs) (pack dst g.refs) ∧ Dominates g (pack src g.refs) (pack dst g.refs)

instance (g : Group) : Decidable (Verified g) := by unfold Verified; infer_instance

open Lean Elab Term
elab "leaf_groups% " t:term : term => do
  let .lit (.strVal text) := (← elabTermEnsuringType t (mkConst ``String)).consumeMData
    | throwError "Expected a string"
  let mut gs := #[]
  for line in text.trimAscii.toString.splitOn "\n" do
    let some (i :: e :: xs) := (line.splitOn " ").mapM String.toNat? | throwError "Invalid group"
    let refs ← Lean.Meta.mkListLit (mkConst ``Nat) (xs.map mkRawNatLit)
    gs := gs.push (mkApp3 (mkConst ``Group.mk) (mkRawNatLit i) (mkRawNatLit e) refs)
  Lean.Meta.mkListLit (mkConst ``Group) gs.toList
end MarkedTreeCut.FivePalette.Register.Packed

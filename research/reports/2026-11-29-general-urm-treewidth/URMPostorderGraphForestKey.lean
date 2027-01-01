import URMPostorderGraphForestFields
import URMPostorderGraphSignedRows

/-!
The numbered forest row shape of URMRows with the token cardinality
written as b+m. Keep even inactive ranks and endpoint order. There
is no assumption of canonicity, validity or a particular forest rule.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.ForestKey
open ForestFields
variable {b m n R : Nat}

abbrev Vertex (b n : Nat) := Fin b ⊕ Fin n
abbrev Token (b m : Nat) := Fin b ⊕ Fin m
abbrev Shape (b n m : Nat) :=
  (Fin b → Bool) × (Fin b → Bool) × (Fin m → Vertex b n × Vertex b n) ×
    (Fin m → Bool) × (Token b m → Fin (b+m+1))

abbrev Bound (b : Nat) := Fin (3*b+1)
abbrev Key (b : Nat) := Σ n : Bound b, Σ m : Bound b, Shape b n.val m.val
def digit (b : Nat) := (b+1).log2+3

theorem room (b : Nat) : 4*b+2 ≤ 2^(digit b) := by
  have h : b+1 < 2^((b+1).log2+1) := Nat.lt_log2_self
  rw [digit,show (b+1).log2+3 = (b+1).log2+1+2 by omega,Nat.pow_add]
  omega

private theorem layer (b m : Nat) (hm : m ≤ 3*b) :
    b*1+(b*1+(m*(digit b+digit b)+(m*1+(b*digit b+m*digit b)))) ≤ digit b*(15*b) := by
  have a := Nat.mul_le_mul_right (digit b) hm
  have c := Nat.mul_le_mul_left b (show 1 ≤ digit b by unfold digit; omega)
  rw [Nat.mul_add,Nat.mul_comm (digit b),Nat.mul_assoc]
  rw [Nat.mul_assoc] at a
  omega

def shape (b : Nat) (n m : Bound b) : Field (Shape b n.val m.val) (digit b*(15*b)) :=
  let a := Field.bit.array b
  let v := Field.vertex b n.val (digit b) (Nat.le_trans (by omega) (room b))
  let edges := (v.pair v).array m.val
  let ranks := (Field.index (b+m.val+1) (digit b) (Nat.le_trans (by omega) (room b))).split b m.val
  (a.pair (a.pair (edges.pair ((Field.bit.array m.val).pair ranks)))).widen
    (layer b m.val (by omega))

def field (b : Nat) : Field (Key b) (Width.key b) :=
  let dim := Field.index (3*b+1) (digit b) (Nat.le_trans (by omega) (room b))
  (dim.dependent (γ := fun n => Σ m : Bound b, Shape b n.val m.val)
    (fun n => dim.dependent (γ := fun m => Shape b n.val m.val) (shape b n))).widen
      (by rw [Width.key,Nat.mul_add]; unfold digit; omega)

def empty (b : Nat) : Key b :=
  ⟨0,0,fun _ => false,fun _ => false,Fin.elim0,Fin.elim0,fun _ => 0⟩

def put (x : Key b) := (field b).put x ^^^ (field b).put (empty b)
def get (b : Nat) (k : BitVec (Width.key b)) :=
  (field b).get (k ^^^ (field b).put (empty b))

theorem read (x : Key b) : get b (put x) = some x := by
  rw [get,put,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,Field.read]

theorem root (b : Nat) : put (empty b) = Ruler.query b := by
  rw [put,BitVec.xor_self]
  rfl

def codec (b R : Nat) : Typed.Codec (Key b) (BitVec R) (Width.key b) where
  key := put
  bits := Bitmap.pad R
  inj x y h := Option.some.inj ((read x).symm.trans ((congrArg (get b) h).trans (read y)))

def format (b R : Nat) : Ordinal.Format (codec b R) R where
  key := get b
  payload x := some (Bitmap.trim R x)
  key_read := read
  payload_read x := congrArg some (Bitmap.unpad x _)
  size x := by
    change (Bitmap.pad R x).length = R
    rw [Bitmap.pad,List.length_append,length_word,List.length_replicate,Nat.sub_self,Nat.add_zero]

end URMBitRun.Graph.ForestKey

#print axioms URMBitRun.Graph.ForestKey.room
#print axioms URMBitRun.Graph.ForestKey.field
#print axioms URMBitRun.Graph.ForestKey.read
#print axioms URMBitRun.Graph.ForestKey.root
#print axioms URMBitRun.Graph.ForestKey.format

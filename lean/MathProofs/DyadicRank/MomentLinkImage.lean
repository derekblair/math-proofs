import MathProofs.DyadicRank.MomentLinkStore
import MathProofs.DyadicRank.MomentWireBlock

/-! A head or successor uses n as its null code. A snapshot of
the four banks occupies exactly four words per vertex, also at
order zero. The decoder is total on short or arbitrary inputs. -/
noncomputable section
namespace DyadicRank.MomentLink
open Arena (Word narrow narrow_ok)
open Batch (bits lt_two_pow)
open MomentWire (Cells Code dump load word)
variable {n : ℕ}

def address : Ptr n → Word (bits n)
  | none => narrow (bits n) n
  | some x => narrow (bits n) x.val

def pointer (n : ℕ) (v : Word (bits n)) : Ptr n :=
  if h : v.val < n then some ⟨v.val,h⟩ else none

theorem pointer_address (a : Ptr n) : pointer n (address a) = a := by
  cases a with
  | none =>
    have h : ¬ (address (n := n) none).val < n := by
      rw [address,narrow_ok _ _ (lt_two_pow n)]
      exact lt_irrefl _
    rw [pointer,dite_eq_right h]
  | some x =>
    have h : (address (some x)).val = x.val := narrow_ok _ _ (x.isLt.trans (lt_two_pow n))
    rw [pointer,dite_eq_left (h.trans_lt x.isLt)]
    exact congrArg some (Fin.ext h)

abbrev Duo (n : ℕ) := Word (bits n) × Word (bits n)
abbrev Row (n : ℕ) := Duo n × Duo n

def schema (n : ℕ) : Code (Row n) :=
  let c := word (bits n)
  (c.pair c).pair (c.pair c)

def row (s : Banks n) (x : Fin n) : Row n :=
  ((address (some (s.tag x)),address (s.head x)),(address (s.link x),s.size x))

def getRow (a : Array (Row n)) (x : Fin n) : Row n :=
  let z := narrow (bits n) 0
  a[x.val]?.getD ((z,z),(z,z))

theorem getRow_eq (s : Banks n) : getRow (n := n) (Array.ofFn (row s)) = row s := by
  funext i
  have hi : i.val < (Array.ofFn (row s)).size := by rw [Array.size_ofFn]; exact i.isLt
  simp only [getRow,Array.getElem?_eq_getElem hi,Option.getD_some,Array.getElem_ofFn,Fin.eta]

def decode (n : ℕ) (a : Array (Row n)) : Banks n :=
  let r := getRow (n := n) a
  ⟨fun x => (pointer n (r x).1.1).getD x,fun x => pointer n (r x).1.2,
    fun x => pointer n (r x).2.1,fun x => (r x).2.2⟩

theorem decode_eq (s : Banks n) : decode n (Array.ofFn (row s)) = s := by
  simp only [decode,getRow_eq]
  simp only [row,pointer_address,Option.getD_some]

def width (n : ℕ) := n*(4*bits n)

def image (s : Banks n) := dump (schema n) (Array.ofFn (row s))

theorem image_length (s : Banks n) : (image s).length = width n := by
  rw [image,MomentWire.dump_size,Array.size_ofFn,width]
  change n*((bits n + bits n)+(bits n + bits n)) = _
  ring

def reload (n : ℕ) (v : Cells) :=
  let a := load (schema n) n v
  (decode n a.1,a.2)

theorem reload_image (s : Banks n) (v : Cells) : reload n (image s ++ v) = (s,v) := by
  have hr := MomentWire.load_dump (schema n) (Array.ofFn (row s)) v
  rw [Array.size_ofFn] at hr
  simp only [reload,image,hr,decode_eq]

end DyadicRank.MomentLink

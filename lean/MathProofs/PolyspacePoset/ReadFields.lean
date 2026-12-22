import MathProofs.PolyspacePoset.BitCursor

/-! Implement the list and scalar decoders by cursor programs. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n : ℕ}

def flagCursor : BitCursor Bool := tagCursor >>= fun b => pure (b.getD false)

theorem cursor_flag (t : Strip) : flagCursor.read t = readFlag t := by
  cases t <;> simp only [flagCursor,BitCursor.read_bind,cursor_tag,cursor_nil,
    BitCursor.read_stop,readFlag] <;> rfl

def pointCursor (p : Machine.Matrix n) : BitCursor (Option (Point p)) :=
  natCursor >>= fun j =>
    match j with
    | 0 => pure none
    | i+1 => pure (if h : i < n then some ⟨⟨i,h⟩⟩ else none)

theorem cursor_point (p : Machine.Matrix n) (t : Strip) :
    (pointCursor p).read t = readPoint p t := by
  rw [pointCursor,BitCursor.read_bind,cursor_nat,readPoint]
  cases takeNat t with
  | mk i s => cases i <;> exact BitCursor.read_stop _ _

def listCursor (p : Machine.Matrix n) : ℕ → BitCursor (DomainList p)
  | 0 => pure []
  | k+1 => pointCursor p >>= fun x => listCursor p k >>= fun l => pure (x.toList ++ l)

theorem cursor_list (p : Machine.Matrix n) (k : ℕ) (t : Strip) :
    (listCursor p k).read t = readLabels p k t := by
  induction k generalizing t with
  | zero => exact BitCursor.read_stop _ _
  | succ k ih =>
    simp only [listCursor,BitCursor.read_bind,cursor_point,ih,BitCursor.read_stop,readLabels]

def domainCursor (p : Machine.Matrix n) : BitCursor (DomainList p) :=
  natCursor >>= listCursor p

theorem cursor_domain (p : Machine.Matrix n) (t : Strip) :
    (domainCursor p).read t = takeDomain p t := by
  simp only [domainCursor,BitCursor.read_bind,cursor_nat,cursor_list,takeDomain]

def pairCursor : BitCursor (Option Bool × Option Bool) :=
  tagCursor >>= fun a => tagCursor >>= fun b => pure (a,b)

theorem cursor_pair (a b : Bool) (t : Strip) :
    pairCursor.read (a::b::t) = ((some a,some b),t) := by
  simp only [pairCursor,BitCursor.read_bind,cursor_tag,BitCursor.read_stop]

theorem cursor_short (a : Bool) : pairCursor.read [a] = ((some a,none),[]) := rfl

theorem cursor_empty : pairCursor.read [] = ((none,none),[]) := rfl

end PolyspacePoset.Store

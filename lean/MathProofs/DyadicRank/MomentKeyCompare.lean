import MathProofs.DyadicRank.MomentKeyDraw

/-! Report generation may reorder a sum. Compare both its size and
its value on arbitrary ring inputs, including dual inputs. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset Tape.Formula MomentShore Route (Input)
variable {n : ℕ} {I V J R : Type} [CommRing R]

def Same (z : J → R) (x : Ticket J) (y : Tape.Formula J) :=
  x.expr.size = y.size ∧ value z x.expr = value z y

variable {z : J → R}

theorem same_both {a b : Ticket J} {f g : Tape.Formula J} (ha : Same z a f)
    (hb : Same z b g) : Same z (both a b) (.node true f g) := by
  constructor
  · simp only [both,size,ha.1,hb.1]
  · simp only [both,value,if_pos rfl,ha.2,hb.2]

theorem same_loop (s : Finset V) (f : V → Ticket J) (g : V → Tape.Formula J)
    (h : ∀ a, Same z (f a) (g a)) :
    Same z (loop s f) (gather s g) := by
  simp only [Same,loop,size_gather,value_gather]
  constructor
  · exact congrArg (1+·) (sum_congr rfl fun a _ => congrArg (·+1) (h a).1)
  · exact sum_congr rfl fun a _ => (h a).2

variable [DecidableEq I] [Fintype I] {D : Book n} {S : Finset (Key n)}
variable {B C : Finset I} {N : Input n} {s t : Finset (Fin n)}

theorem same_tuples (hu : D.Unique) (hv : ∀ a ∈ S, D.Valid a)
    (hc : S.image D.read = colors N s t B C)
    (f : Tuple S B C → Ticket J) (g : (I → Finset (Fin n)) → Tape.Formula J)
    (h : ∀ a, Same z (f a) (g (decode D a))) :
    Same z (loop univ f) (gather (slates N s t B C) g) := by
  simp only [Same,loop,size_gather,value_gather]
  constructor
  · apply congrArg (1+·)
    exact sum_tuples hu hv hc _ _ fun a => congrArg (·+1) (h a).1
  · exact sum_tuples hu hv hc _ _ fun a => (h a).2

end DyadicRank.MomentKey

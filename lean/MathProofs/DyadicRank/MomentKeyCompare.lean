import MathProofs.DyadicRank.MomentKeyDraw

/-! Report generation may reorder a sum. Compare both its size and
its value on arbitrary ring inputs, including dual inputs. -/
noncomputable section
namespace DyadicRank.MomentKey
open Finset Tape.Formula MomentShore
open Route (Input)
variable {n : ℕ} {I V J R : Type} [CommRing R]

def Same (z : J → R) (x : Ticket J) (y : Tape.Formula J) :=
  x.expr.size = y.size ∧ value z x.expr = value z y

variable {z : J → R}

theorem same_both {a b : Ticket J} {f g : Tape.Formula J} (ha : Same z a f)
    (hb : Same z b g) : Same z (both a b) (.node true f g) := by
  constructor
  · simp only [both,size,ha.1,hb.1]
  · simp only [both,value,ite_eq_left rfl,ha.2,hb.2]

theorem loop_size {xs : List V} {s : Finset V} (hp : xs.Perm s.toList) (f : V → Ticket J) :
    (loop xs f).expr.size = 1+∑ a ∈ s, ((f a).expr.size+1) := by
  simp only [loop,size_collect]
  rw [(hp.map (fun a => (f a).expr.size+1)).sum_eq,sum_map_toList]

theorem loop_value {xs : List V} {s : Finset V} (hp : xs.Perm s.toList) (z : J → R)
    (f : V → Ticket J) : value z (loop xs f).expr = ∑ a ∈ s, value z (f a).expr := by
  simp only [loop,value_collect]
  rw [(hp.map (fun a => value z (f a).expr)).sum_eq,sum_map_toList]

theorem same_loop {xs : List V} {s : Finset V} (hp : xs.Perm s.toList)
    (f : V → Ticket J) (g : V → Tape.Formula J)
    (h : ∀ a, Same z (f a) (g a)) :
    Same z (loop xs f) (gather s g) := by
  rw [Same,loop_size hp,loop_value hp,size_gather,value_gather]
  constructor
  · exact congrArg (1+·) (sum_congr rfl fun a _ => congrArg (·+1) (h a).1)
  · exact sum_congr rfl fun a _ => (h a).2

variable [DecidableEq I] [Fintype I] {D : Book n} {S : Finset (Key n)}
variable {B C : Finset I} {N : Input n} {s t : Finset (Fin n)}

theorem same_tuples (hu : D.Unique) (hs : none ∈ S) (hv : ∀ a ∈ S, D.Valid a)
    (hc : S.image D.read = colors N s t B C)
    (f : Tuple S B C → Ticket J) (g : (I → Finset (Fin n)) → Tape.Formula J)
    (h : ∀ a, Same z (f a) (g (decode D a))) :
    Same z (loop (tuples S B C) f) (gather (slates N s t B C) g) := by
  have hp := tuples_perm hs B C
  rw [Same,loop_size hp,loop_value hp,size_gather,value_gather]
  constructor
  · apply congrArg (1+·)
    exact sum_tuples hu hv hc _ _ fun a => congrArg (·+1) (h a).1
  · exact sum_tuples hu hv hc _ _ fun a => (h a).2

end DyadicRank.MomentKey

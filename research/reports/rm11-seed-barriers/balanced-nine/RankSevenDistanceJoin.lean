import Lean

namespace BalancedNine.DistanceJoin

def removed (f g : Bool) : Bool := f && !g
def added (f g : Bool) : Bool := !f && g
def recover (f o i : Bool) : Bool := (f && !o) || i

theorem exact_join (f g : Bool) :
    recover f (removed f g) (added f g) = g ∧
    (removed f g && added f g) = false := by
  cases f <;> cases g <;> decide

theorem unique_changes (f o i : Bool)
    (hfo : o=true → f=true) (hni : i=true → f=false) :
    removed f (recover f o i) = o ∧ added f (recover f o i) = i := by
  cases f <;> cases o <;> cases i <;> simp_all [removed, added, recover]

-- This is the pointwise relation used by the finite dictionary join.
theorem exact_join_set {α : Type} (f g : α → Bool) :
    (fun x => recover (f x) (removed (f x) (g x)) (added (f x) (g x))) = g := by
  funext x
  exact (exact_join (f x) (g x)).1

#print axioms exact_join
#print axioms unique_changes
#print axioms exact_join_set

end BalancedNine.DistanceJoin

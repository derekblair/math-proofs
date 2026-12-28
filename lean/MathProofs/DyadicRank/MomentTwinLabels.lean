import MathProofs.DyadicRank.MomentTwinTrie
import MathProofs.DyadicRank.WalkRows

/-! Insert the vertices in reverse order so that a duplicate key
keeps the first vertex. A second pass names each row by lookup. -/
namespace DyadicRank.MomentTwin
open Route (Input)
variable {n : ℕ}

def dictionary (A : Input n) : List (Fin n) → Dict n × ℕ
  | [] => (.empty,0)
  | x::xs =>
    let t := dictionary A xs
    let u := Dict.label x (code (A x)) t.1
    (u.1,t.2+u.2)

theorem dictionary_hit (A : Input n) (xs : List (Fin n)) (x : Fin n) (hx : x ∈ xs) :
    ∃ y, (Dict.lookup (code (A x)) (dictionary A xs).1).1 = some y ∧ A y = A x := by
  induction xs with
  | nil => simp at hx
  | cons z xs ih =>
    simp only [dictionary,Dict.lookup_label]
    by_cases h : code (A x) = code (A z)
    · rw [if_pos h]
      exact ⟨z,rfl,(code_injective h).symm⟩
    · rw [if_neg h]
      exact ih ((List.mem_cons.mp hx).resolve_left (fun e => h (congrArg (fun i => code (A i)) e)))

def names (A : Input n) (x : Fin n) :=
  (Dict.lookup (code (A x)) (dictionary A (List.finRange n)).1).1.getD x

theorem names_hit (A : Input n) (x : Fin n) : A (names A x) = A x := by
  obtain ⟨y,he,hy⟩ := dictionary_hit A _ x (List.mem_finRange x)
  rw [names,he]
  exact hy

theorem names_iff (A : Input n) (x y : Fin n) : names A x = names A y ↔ A x = A y := by
  constructor
  · intro h
    exact (names_hit A x).symm.trans ((congrArg A h).trans (names_hit A y))
  · intro h
    obtain ⟨z,he,_⟩ := dictionary_hit A _ y (List.mem_finRange y)
    rw [names,names,h,he]
    rfl

end DyadicRank.MomentTwin

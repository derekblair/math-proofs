import MathProofs.ATSPCore.Boolean

/-! Relocate instruction lists. Older registers are addressed relative
to the newest one, so a list placed on top of another keeps its own
addresses and reads the lower list by a shifted offset. -/
namespace ATSPCore.Emit
open Circuit
variable {I : Type} {k n : ℕ}

def shiftPin (k : ℕ) : Pin I → Pin I
  | .localBit i => .localBit (k+i)
  | .input i => .input i
  | .low => .low

lemma relocated {p : Pin I} (a : p.valid n) : (shiftPin k p).valid (k+n) := by
  cases p with
  | localBit i => exact Nat.add_lt_add_left a _
  | _ => trivial

lemma older (p : Pin I) (x : I → Bool) (r s : List Bool) :
    (shiftPin r.length p).get x (r++s) = p.get x s := by
  cases p with
  | localBit i => simp [shiftPin,Pin.get,List.getElem?_append_right]
  | _ => rfl

lemma suffix (x : I → Bool) (u v : List (Instruction I)) :
    ∃ r, r.length = u.length ∧ execute x (u++v) = r++execute x v := by
  induction u with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons i u ih =>
    obtain ⟨r,e,t⟩ := ih
    refine ⟨i.table (i.a.get x (execute x (u++v))) (i.b.get x (execute x (u++v)))::r,
      by simp [e],?_⟩
    change _ :: execute x (u++v) = _ :: (r ++ execute x v)
    exact congrArg (List.cons (i.table (i.a.get x (execute x (u++v)))
      (i.b.get x (execute x (u++v))))) t

lemma keep (p : Pin I) (x : I → Bool) (u v : List (Instruction I)) :
    (shiftPin u.length p).get x (execute x (u++v)) = p.get x (execute x v) := by
  obtain ⟨r,e,t⟩ := suffix x u v
  rw [t,← e,older]

lemma Pin.widen {p : Pin I} (h : p.valid n) (e : n ≤ k) : p.valid k := by
  cases p with
  | localBit i => exact Nat.lt_of_lt_of_le h e
  | _ => trivial

lemma Pin.front {p : Pin I} (x : I → Bool) {r : List Bool} (s : List Bool)
    (h : p.valid r.length) : p.get x (r++s) = p.get x r := by
  cases p with
  | localBit i => simp [Pin.get,List.getElem?_append_left (show i < r.length from h)]
  | _ => rfl

lemma ordered_append {u v : List (Instruction I)} (hu : ordered u) (hv : ordered v) :
    ordered (u++v) := by
  induction u with
  | nil => exact hv
  | cons i u ih =>
    obtain ⟨h,a,b⟩ := hu
    exact ⟨ih h,Pin.widen a (List.sublist_append_left u v).length_le,
      Pin.widen b (List.sublist_append_left u v).length_le⟩

/-- A list that reads only its own registers runs the same on top of another list. -/
lemma execute_append (x : I → Bool) {u : List (Instruction I)} (hu : ordered u)
    (v : List (Instruction I)) : execute x (u++v) = execute x u ++ execute x v := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    obtain ⟨h,a,b⟩ := hu
    change Instruction.run i x (execute x (u++v)) = Instruction.run i x (execute x u) ++ _
    rw [ih h]
    have t := registers x u
    simp only [Instruction.run,List.cons_append]
    rw [Pin.front x _ (t ▸ a),Pin.front x _ (t ▸ b)]

end ATSPCore.Emit

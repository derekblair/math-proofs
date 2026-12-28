import HasseAffineFrame

/-! Expose exactly the initial bits needed by a path through one
instruction. Work backwards. A push supplies the next read on that
stack, if there is one. An empty read needs no input digit. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions
variable {K L : Type} [DecidableEq K]

private def undo (d : Fin 5) (xs : List Bool) :=
  if d = 0 then xs else if d = 1 then false :: xs else if d = 2 then true :: xs else xs.tail

def front : Path K → Store K
  | [], _ => []
  | (k,d) :: ds, j => if j = k then undo d (front ds j) else front ds j

theorem front_put (k : K) (b : Bool) (ds : Path K) :
    front ((k,if b then 4 else 3) :: ds) k = (front ds k).tail := by
  cases b <;> rw [front,ite_eq_left rfl] <;> rfl

theorem front_pop (k : K) (o : Option Bool) (ds : Path K) :
    front ((k,popDigit o) :: ds) k = o.toList ++ front ds k := by
  rw [front,ite_eq_left rfl]
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

def Covers (s : Store K) (ds : Path K) : Prop :=
  ∀ k, ∃ t, s k = front ds k ++ t

theorem covers_actions (c : Code K L) (s : Store K) : Covers s (actions c s) := by
  induction c generalizing s with
  | jump | halt => exact fun k => ⟨s k,rfl⟩
  | put k b q ih =>
    let v := Function.update s k (b :: s k)
    intro j
    obtain ⟨tail,eq⟩ := ih v j
    rw [actions]
    by_cases h : j = k
    · subst j
      rw [front_put]
      change Function.update s k (b :: s k) k = front (actions q v) k ++ tail at eq
      rw [Function.update_self] at eq
      change ∃ t, s k = (front (actions q v) k).tail ++ t
      cases e : front (actions q v) k with
      | nil => exact ⟨s k,rfl⟩
      | cons a xs =>
        rw [e,List.cons_append] at eq
        exact ⟨tail,(List.cons.inj eq).2⟩
    · refine ⟨tail,?_⟩
      rw [front,ite_eq_right h]
      simpa only [v,Function.update_of_ne h] using eq
  | take k f ih =>
    let v := Function.update s k (s k).tail
    intro j
    obtain ⟨tail,eq⟩ := ih (s k).head? v j
    rw [actions]
    by_cases h : j = k
    · subst j
      refine ⟨tail,?_⟩
      change Function.update s k (s k).tail k = front (actions (f (s k).head?) v) k ++ tail at eq
      rw [Function.update_self] at eq
      rw [front_pop,List.append_assoc,← eq]
      cases s k <;> rfl
    · refine ⟨tail,?_⟩
      rw [front,ite_eq_right h]
      simpa only [v,Function.update_of_ne h] using eq

end HasseCounting.Stack.Replay.Batch

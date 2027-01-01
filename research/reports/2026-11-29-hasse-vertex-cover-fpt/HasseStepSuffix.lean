import HasseStepFront

/-! Running the same instruction on shorter stacks. A cut may be
anywhere below the exposed bits. The unexamined suffix of each stack
is the same before and after the compiled step. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions
variable {K L : Type} [DecidableEq K] {s p t : Store K} {k : K} {ds : Path K}

private theorem push_cover {b : Bool}
    (full : Covers (Function.update s k (b :: s k)) ds)
    (short : Covers p ((k,if b then 4 else 3) :: ds)) :
    Covers (Function.update p k (b :: p k)) ds := by
  intro j
  obtain ⟨tail,h⟩ := short j
  by_cases eq : j = k
  · subst j
    obtain ⟨_,src⟩ := full k
    rw [Function.update_self] at src ⊢
    rw [front_put] at h
    cases e : front ds k with
    | nil => exact ⟨b :: p k,rfl⟩
    | cons a xs =>
      rw [e,List.cons_append] at src
      rw [e] at h
      exact ⟨tail,congrArg₂ List.cons (List.cons.inj src).1 h⟩
  · rw [front,ite_eq_right eq] at h
    rw [Function.update_of_ne eq]
    exact ⟨tail,h⟩

def SplitAt (s p t : Store K) : Prop := ∀ j, s j = p j ++ t j

private theorem pull_cover (same : SplitAt s p t)
    (short : Covers p ((k,popDigit (s k).head?) :: ds)) :
    (p k).head? = (s k).head? ∧
    SplitAt (Function.update s k (s k).tail) (Function.update p k (p k).tail) t ∧
    Covers (Function.update p k (p k).tail) ds := by
  obtain ⟨tail,h⟩ := short k
  rw [front_pop,List.append_assoc] at h
  have localEq : (p k).head? = (s k).head? ∧ (s k).tail = (p k).tail ++ t k ∧
      (p k).tail = front ds k ++ tail := by
    have e := same k
    cases hs : s k with
    | nil =>
      rw [hs] at e h
      cases hp : p k with
      | nil =>
        rw [hp] at e h
        change [] = t k at e
        rw [← e]
        exact ⟨rfl,rfl,h⟩
      | cons b xs =>
        rw [hp,List.cons_append] at e
        cases e
    | cons b xs =>
      rw [hs] at h e
      change p k = b :: (front ds k ++ tail) at h
      rw [h] at e ⊢
      exact ⟨rfl,(List.cons.inj e).2,rfl⟩
  refine ⟨localEq.1,?_,?_⟩
  · intro j
    by_cases eq : j = k
    · subst j
      rw [Function.update_self,Function.update_self]
      exact localEq.2.1
    · rw [Function.update_of_ne eq,Function.update_of_ne eq]
      exact same j
  · intro j
    by_cases eq : j = k
    · subst j
      rw [Function.update_self]
      exact ⟨tail,localEq.2.2⟩
    · have e := short j
      rw [front,ite_eq_right eq] at e
      rw [Function.update_of_ne eq]
      exact e

theorem execute_front (c : Code K L) (same : SplitAt s p t) (short : Covers p (actions c s)) :
    actions c p = actions c s ∧ (execute c p).1 = (execute c s).1 ∧
      SplitAt (execute c s).2 (execute c p).2 t := by
  induction c generalizing s p with
  | jump | halt => exact ⟨rfl,rfl,same⟩
  | put k b q ih =>
    have next : SplitAt (Function.update s k (b :: s k)) (Function.update p k (b :: p k)) t := by
      intro j
      by_cases eq : j = k
      · subst j
        rw [Function.update_self,Function.update_self,List.cons_append,same k]
      · rw [Function.update_of_ne eq,Function.update_of_ne eq]
        exact same j
    rw [actions] at short
    have smaller := push_cover (covers_actions q (Function.update s k (b :: s k))) short
    obtain ⟨acts,rest⟩ := @ih _ _ next smaller
    rw [actions,actions,acts]
    exact ⟨rfl,rest⟩
  | take k f ih =>
    rw [actions] at short
    obtain ⟨bit,next,smaller⟩ := pull_cover same short
    obtain ⟨acts,rest⟩ := @ih (s k).head? _ _ next smaller
    rw [actions,actions,execute,execute,bit,acts]
    exact ⟨rfl,rest⟩

end HasseCounting.Stack.Replay.Batch

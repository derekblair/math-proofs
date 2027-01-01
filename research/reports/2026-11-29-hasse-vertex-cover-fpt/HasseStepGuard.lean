import HasseFrontStep

/-! Extending a short stack file preserves its addressed path exactly
when no failed read could see a bit of the added suffix. In particular
a push can mask a suffix, even on a stack also read at this label. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions
variable {K L : Type} {s p t : Store K} {ds : Path K}

def ClearMisses (ds : Path K) (t : Store K) : Prop :=
  ∀ k, (k,0) ∈ ds → t k = []

private theorem clear_cons (k : K) (d : Fin 5) :
    ClearMisses ((k,d) :: ds) t ↔ (d = 0 → t k = []) ∧ ClearMisses ds t := by
  constructor
  · intro h
    exact ⟨fun eq => h k (by rw [eq]; exact List.mem_cons_self),
      fun j mem => h j (List.mem_cons_of_mem _ mem)⟩
  · rintro ⟨head,tail⟩ j mem
    rcases List.mem_cons.mp mem with eq | more
    · have key : j = k := congrArg Prod.fst eq
      have digit : (0 : Fin 5) = d := congrArg Prod.snd eq
      rw [key]
      exact head digit.symm
    · exact tail j more

variable [DecidableEq K]

private theorem read_more (same : SplitAt s p t) (k : K)
    (ok : popDigit (p k).head? = 0 → t k = []) :
    (s k).head? = (p k).head? ∧
    SplitAt (Function.update s k (s k).tail) (Function.update p k (p k).tail) t := by
  have localEq : (s k).head? = (p k).head? ∧ (s k).tail = (p k).tail ++ t k := by
    rw [same k]
    cases e : p k with
    | nil =>
      rw [e] at ok
      rw [ok rfl]
      exact ⟨rfl,rfl⟩
    | cons => exact ⟨rfl,rfl⟩
  refine ⟨localEq.1,?_⟩
  intro j
  by_cases eq : j = k
  · subst j
    rw [Function.update_self,Function.update_self]
    exact localEq.2
  · rw [Function.update_of_ne eq,Function.update_of_ne eq]
    exact same j

theorem extend_iff (c : Code K L) (same : SplitAt s p t) :
    actions c s = actions c p ↔ ClearMisses (actions c p) t := by
  induction c generalizing s p with
  | jump | halt => simp [actions,ClearMisses]
  | put k b q ih =>
    have next : SplitAt (Function.update s k (b :: s k)) (Function.update p k (b :: p k)) t := by
      intro j
      by_cases eq : j = k
      · subst j
        rw [Function.update_self,Function.update_self,List.cons_append,same k]
      · rw [Function.update_of_ne eq,Function.update_of_ne eq]
        exact same j
    have nz : (if b then (4 : Fin 5) else 3) ≠ 0 := by cases b <;> decide
    rw [actions,actions,List.cons.injEq,clear_cons,@ih _ _ next]
    simp [nz]
  | take k f ih =>
    rw [actions,actions,List.cons.injEq,clear_cons]
    constructor
    · rintro ⟨digit,rest⟩
      have eq : popDigit (s k).head? = popDigit (p k).head? := congrArg Prod.snd digit
      have nz (b : Bool) : popDigit (some b) ≠ 0 := by cases b <;> decide
      have safe : popDigit (p k).head? = 0 → t k = [] := by
        intro zero
        rw [same k] at eq
        cases e : p k with
        | cons b xs => rw [e] at zero; exact (nz b zero).elim
        | nil =>
          rw [e,List.nil_append] at eq
          cases h : t k with
          | nil => rfl
          | cons b xs => rw [h] at eq; exact (nz b eq).elim
      obtain ⟨bit,next⟩ := read_more same k safe
      rw [bit] at rest
      exact ⟨safe,(@ih (p k).head? _ _ next).mp rest⟩
    · rintro ⟨safe,more⟩
      obtain ⟨bit,next⟩ := read_more same k safe
      rw [bit]
      exact ⟨rfl,(@ih (p k).head? _ _ next).mpr more⟩

/-- Local conditions on a proposed path, independent of how it was found. -/
def Guarded (c : Code K L) (s : Store K) (ds : Path K) : Prop :=
  actions c (front ds) = ds ∧ SplitAt s (front ds) (suffixes s ds) ∧
    ClearMisses ds (suffixes s ds)

theorem guarded_iff (c : Code K L) (s : Store K) (ds : Path K) :
    Guarded c s ds ↔ actions c s = ds := by
  constructor
  · rintro ⟨path,split,clear⟩
    exact ((extend_iff c split).mpr (by rw [path]; exact clear)).trans path
  · intro h
    have enough : Covers s ds := by rw [← h]; exact covers_actions _ _
    have split : SplitAt s (front ds) (suffixes s ds) := by
      intro j
      obtain ⟨tail,e⟩ := enough j
      rw [suffixes,e,List.drop_left' (show (front ds j).length = (front ds j).length from rfl)]
    have short : Covers (front ds) (actions c s) := by
      rw [h]
      exact fun j => ⟨[],(List.append_nil _).symm⟩
    have path := (execute_front c split short).1
    have clear := (extend_iff c split).mp path.symm
    rw [path,h] at clear
    exact ⟨path.trans h,split,clear⟩

end HasseCounting.Stack.Replay.Batch

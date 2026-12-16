import HasseStackCode

/-! Reusable routines for one finite controller. A routine has its own
labels, exits and named stacks. Mounting renames all three injectively.
A routine trace becomes a trace of the whole program with the same
number of transitions. Stacks outside the image are left untouched. -/
namespace HasseCounting.Stack

/-- An injective renaming of stacks with a decidable partial inverse. -/
structure Rename (K K' : Type) where
  map : K → K'
  inv : K' → Option K
  inv_map : ∀ k, inv (map k) = some k
  map_inv : ∀ {k' k}, inv k' = some k → map k = k'

namespace Rename

variable {K K' : Type} (ρ : Rename K K')

/-- Place a small store inside a large one. -/
def embed (rest : Store K') (s : Store K) : Store K' := fun k' =>
  match ρ.inv k' with
  | some k => s k
  | none => rest k'

@[simp] theorem embed_map (rest : Store K') (s : Store K) (k : K) :
    ρ.embed rest s (ρ.map k) = s k := by
  simp [embed,ρ.inv_map]

theorem embed_out (rest : Store K') (s : Store K) {k' : K'} (h : ρ.inv k' = none) :
    ρ.embed rest s k' = rest k' := by
  simp [embed,h]

variable [DecidableEq K] [DecidableEq K']

theorem embed_update (rest : Store K') (s : Store K) (k : K) (v : List Bool) :
    Function.update (ρ.embed rest s) (ρ.map k) v = ρ.embed rest (Function.update s k v) := by
  funext k'
  by_cases e : k' = ρ.map k
  · subst e
    simp [embed,ρ.inv_map]
  · rw [Function.update_of_ne e]
    unfold embed
    cases h : ρ.inv k' with
    | none => rfl
    | some j =>
      have : j ≠ k := fun g => e (by rw [← ρ.map_inv h,g])
      simp [Function.update_of_ne this]

omit [DecidableEq K] [DecidableEq K'] in
theorem embed_self (S : Store K') : ρ.embed S (fun k => S (ρ.map k)) = S := by
  funext k'
  unfold embed
  cases h : ρ.inv k' with
  | none => rfl
  | some k => exact congrArg S (ρ.map_inv h)

end Rename

variable {K K' L L' : Type}

/-- Rename stacks and jump targets of a code tree. -/
def Code.mount (κ : K → K') (g : L → L') : Code K L → Code K' L'
  | .jump l => .jump (g l)
  | .halt => .halt
  | .put k b q => .put (κ k) b (q.mount κ g)
  | .take k f => .take (κ k) fun o => (f o).mount κ g

theorem execute_mount [DecidableEq K] [DecidableEq K'] (ρ : Rename K K') (g : L → L')
    (rest : Store K') (c : Code K L) (s : Store K) :
    execute (c.mount ρ.map g) (ρ.embed rest s) =
      ((execute c s).1.map g, ρ.embed rest (execute c s).2) := by
  induction c generalizing s with
  | jump l => rfl
  | halt => rfl
  | put k b q ih =>
    simp only [Code.mount,execute,Rename.embed_map]
    rw [ρ.embed_update]
    exact ih _
  | take k f ih =>
    simp only [Code.mount,execute,Rename.embed_map]
    rw [ρ.embed_update]
    exact ih _ _

/-- A unary counter shared by the routines. -/
def unary (n : ℕ) : List Bool := List.replicate n true

theorem unary_succ (n : ℕ) : unary (n+1) = true :: unary n := List.replicate_succ

/-- A routine with internal labels `S` and exits `E`. -/
abbrev Routine (K S E : Type) := S → Code K (S ⊕ E)

/-- Run a routine alone, halting at any exit. -/
def Routine.prog {S E : Type} (r : Routine K S E) : Program K (S ⊕ E)
  | .inl s => r s
  | .inr _ => .halt

theorem trace_none {p : Program K L} [DecidableEq K] {s t : Store K} {l : Option L} {n : ℕ}
    (h : Trace p none s l t n) : l = none ∧ t = s ∧ n = 0 := by
  cases h
  exact ⟨rfl,rfl,rfl⟩

/-- `p` runs routine `r` at the labels `ι`, leaving through `ε`, on stacks `ρ`. -/
def Mounted {S E : Type} (p : Program K' L') (ρ : Rename K K') (r : Routine K S E)
    (ι : S → L') (ε : E → L') : Prop :=
  ∀ s, p (ι s) = (r s).mount ρ.map (Sum.elim ι ε)

/-- The identity renaming of stacks. -/
def Rename.id (K : Type) : Rename K K :=
  ⟨fun k => k,some,fun _ => rfl,fun h => Option.some_injective _ h.symm⟩

@[simp] theorem Rename.id_embed (rest s : Store K) : (Rename.id K).embed rest s = s := rfl

variable [DecidableEq K] [DecidableEq K'] {S E : Type}

theorem trace_mount_aux {p : Program K' L'} {ρ : Rename K K'} {r : Routine K S E}
    {ι : S → L'} {ε : E → L'} (hm : Mounted p ρ r ι ε) (rest : Store K')
    {i j : Option (S ⊕ E)} {s t : Store K} {n : ℕ}
    (h : Trace r.prog i s j t n) (some : j.isSome) :
    Trace p (i.map (Sum.elim ι ε)) (ρ.embed rest s) (j.map (Sum.elim ι ε))
      (ρ.embed rest t) n := by
  induction h with
  | refl => exact .refl
  | @step a s₀ b s₁ l u m e tail ih =>
    cases a with
    | inl x =>
      refine .step ?_ (ih some)
      change execute (p (ι x)) _ = _
      rw [hm x,execute_mount]
      rw [show r x = r.prog (.inl x) from rfl,e]
    | inr y =>
      have e' : (b,s₁) = (none,s₀) := e.symm
      cases e'
      obtain ⟨rfl,-,-⟩ := trace_none tail
      simp at some

/-- A routine trace from an entry label to an exit is a trace of the
mounted program with exactly the same number of transitions. -/
theorem Trace.mount {p : Program K' L'} {ρ : Rename K K'} {r : Routine K S E}
    {ι : S → L'} {ε : E → L'} (hm : Mounted p ρ r ι ε) (rest : Store K')
    {a : S} {e : E} {s t : Store K} {n : ℕ}
    (h : Trace r.prog (some (.inl a)) s (some (.inr e)) t n) :
    Trace p (some (ι a)) (ρ.embed rest s) (some (ε e)) (ρ.embed rest t) n :=
  trace_mount_aux hm rest h rfl


end HasseCounting.Stack

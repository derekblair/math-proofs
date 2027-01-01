import HasseStepLog

/-! A literal instruction witness contains one digit for every stack
operation in order, including unsuccessful pops. The initial 1 makes
the encoding unambiguous even for empty paths and leading zeroes. -/
namespace HasseCounting.Stack.Replay.Actions

def number : List (Fin 5) → ℕ
  | [] => 1
  | d :: ds => 5 * number ds + d.val

private theorem positive (ds : List (Fin 5)) : 0 < number ds := by
  induction ds with
  | nil => exact Nat.zero_lt_one
  | cons d ds ih => rw [number]; omega

theorem number_injective : Function.Injective number := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons e es =>
      have := positive es
      rw [number, number] at h
      omega
  | cons d ds ih =>
    intro ys h
    cases ys with
    | nil =>
      have := positive ds
      rw [number, number] at h
      omega
    | cons e es =>
      rw [number, number] at h
      have digit : d = e := Fin.ext (by omega)
      have rest : ds = es := by apply ih; omega
      rw [digit, rest]

def popDigit : Option Bool → Fin 5
  | none => 0
  | some false => 1
  | some true => 2

private theorem pop_injective : Function.Injective popDigit := by
  unfold Function.Injective
  decide

variable {K L : Type} [DecidableEq K]

/-- A single label can touch the same stack several times. Each
operation sees the result of all preceding ones in that label. -/
def actions : Code K L → Store K → List (K × Fin 5)
  | .jump _, _ => []
  | .halt, _ => []
  | .put k b q, s =>
    (k, if b then 4 else 3) :: actions q (Function.update s k (b :: s k))
  | .take k f, s =>
    (k, popDigit (s k).head?) ::
      actions (f (s k).head?) (Function.update s k (s k).tail)

def stamp (c : Code K L) (s : Store K) := number ((actions c s).map Prod.snd).reverse

private theorem path (c : Code K L) (s t : Store K)
    (eq : (actions c s).map Prod.snd = (actions c t).map Prod.snd) :
    actions c s = actions c t ∧ (execute c s).1 = (execute c t).1 := by
  induction c generalizing s t with
  | jump | halt => exact ⟨rfl, rfl⟩
  | put k b q ih =>
    simp only [actions, List.map_cons] at eq
    obtain ⟨same, pc⟩ := ih _ _ (List.cons.inj eq).2
    exact ⟨congrArg ((k, if b then (4 : Fin 5) else 3) :: ·) same, pc⟩
  | take k f ih =>
    simp only [actions, List.map_cons, List.cons.injEq] at eq
    have bit := pop_injective eq.1
    rw [bit] at eq
    obtain ⟨same, pc⟩ := ih _ _ _ eq.2
    rw [actions, actions, execute, execute, bit, same, pc]
    exact ⟨rfl, rfl⟩

/-- Given the instruction tree, the digits determine even the stack
addresses and the exit label. No enumeration of labels is needed. -/
theorem stamp_exact (c : Code K L) (s t : Store K) :
    stamp c s = stamp c t ↔ actions c s = actions c t ∧ (execute c s).1 = (execute c t).1 := by
  constructor
  · intro h
    apply path
    simpa only [List.reverse_reverse] using congrArg List.reverse (number_injective h)
  · intro h
    unfold stamp
    rw [h.1]

def edgeStamp (P : Program K L) (e : Edge K L) : ℕ :=
  match e.1.l with
  | none => 0
  | some i => stamp (P i) e.1.stk

end HasseCounting.Stack.Replay.Actions

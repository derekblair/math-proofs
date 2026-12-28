import HassePackedStep
import HasseStepActions

/-! Inspect all operations of a label on run-length encoded stacks.
Even an empty test has a digit. The algorithm never expands a tape. -/
namespace HasseCounting.Stack.Packed
open Replay.Actions

variable {K L : Type} [DecidableEq K]

def inspect : Code K L → Memory K → List (K × Fin 5)
  | .jump _, _ => []
  | .halt, _ => []
  | .put k b q, s =>
    (k, if b then 4 else 3) :: inspect q (Function.update s k ((b,0) :: s k))
  | .take k f, s =>
    let v := pop (s k)
    (k, popDigit v.1) :: inspect (f v.1) (Function.update s k v.2)

theorem inspect_eq (q : Code K L) (s : Memory K) : inspect q s = actions q (unpack s) := by
  induction q generalizing s with
  | jump | halt => rfl
  | put k b q ih =>
    rw [inspect, actions, ih, unpack_write] <;> rfl
  | take k f ih =>
    simp only [inspect, actions, ih, unpack_write, (pop_spec (s k)).1, (pop_spec (s k)).2]
    <;> rfl

def actionWord (q : Code K L) (s : Memory K) :=
  number ((inspect q s).map Prod.snd).reverse

theorem action_word (q : Code K L) (s : Memory K) :
    actionWord q s = stamp q (unpack s) := by
  rw [actionWord, inspect_eq, stamp]

/-- Check a consecutive run of supplied words from a packed cursor.
An empty list is allowed at halt. An extra instruction fails. -/
def checkWords (P : Program K L) : List ℕ → Option L → Memory K → Bool
  | [], _, _ => true
  | _ :: _, none, _ => false
  | z :: zs, some i, s =>
    let u := issue (P i) s
    z == actionWord (P i) s && checkWords P zs u.1 u.2

theorem check_words_iff {P : Program K L} {pc : Option L} {s : Memory K}
    {t : Store K} {es : List (Replay.Edge K L)}
    (links : Replay.Linked P (cfg pc (unpack s)) es (cfg none t)) (zs : List ℕ) :
    checkWords P zs pc s = true ↔ ∃ tail, es.map (edgeStamp P) = zs ++ tail := by
  induction es generalizing pc s zs with
  | nil =>
    change cfg pc (unpack s) = cfg none t at links
    have halt : pc = none := congrArg (fun c => c.l) links
    subst pc
    cases zs <;> simp [checkWords]
  | cons e es ih =>
    obtain ⟨src, step, more⟩ := links
    cases pc with
    | none => cases step
    | some i =>
      let u := issue (P i) s
      change some (Turing.TM2.stepAux (compile (P i)) none (unpack s)) = some e.2 at step
      rw [compile_exact, issue_eq] at step
      have dst : e.2 = cfg u.1 (unpack u.2) := (Option.some.inj step).symm
      rw [dst] at more
      have head : edgeStamp P e = actionWord (P i) s := by
        rw [action_word, edgeStamp, src] <;> rfl
      cases zs with
      | nil => exact iff_of_true rfl ⟨_, rfl⟩
      | cons z zs =>
        simp only [checkWords, Bool.and_eq_true, beq_iff_eq, List.map_cons, head,
          List.cons_append, List.cons.injEq]
        rw [ih (pc := u.1) (s := u.2) (zs := zs) more]
        constructor
        · rintro ⟨eq, tail, same⟩
          exact ⟨tail, eq.symm, same⟩
        · rintro ⟨tail, eq, same⟩
          exact ⟨eq.symm, tail, same⟩

end HasseCounting.Stack.Packed

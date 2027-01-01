import HasseStepProjection

/-! Invert a projection which saves some complete edges and erases others.
A query skips entire runs. Only the distance from the most recent saved
destination to a requested hidden edge has to be executed. -/
namespace HasseCounting.Stack.Replay.Restore
open Projection

variable {K L E : Type}

abbrev Origin (K L : Type) := Option (Config K L) × ℕ

def deferSteps (a : Origin K L) (saved : Option (Edge K L)) : ℕ → Origin K L
  | 0 => a
  | n+1 => match saved with
    | some e => (some e.2, 0)
    | none => (a.1, a.2 + (n+1))

private theorem skip_more (a : Origin K L) (s : Option (Edge K L)) (n : ℕ) :
    deferSteps (deferSteps a s 1) s n = deferSteps a s (n+1) := by
  cases n with
  | zero => rfl
  | succ n =>
    cases s with
    | some => rfl
    | none =>
      change (a.1, a.2 + 1 + (n+1)) = (a.1, a.2 + (n+1+1))
      rw [show a.2 + 1 + (n+1) = a.2 + (n+1+1) by omega]

variable [DecidableEq K] (P : Program K L) (keep : E → Option (Edge K L))

def resolve (a : Origin K L) : Option (Config K L) :=
  (flip bind (Turing.TM2.step (fun i => compile (P i))))^[a.2] a.1

def readOne (a : Origin K L) : Option (Edge K L) → Option (Edge K L)
  | some e => some e
  | none => match resolve P a with
    | none => none
    | some c => (Turing.TM2.step (fun i => compile (P i)) c).map (fun d => (c,d))

/-- No clock, initial store or input. A miss does not force even
the last pending scan. -/
def seek : Blocks E → ℕ → Origin K L → Option (Edge K L)
  | [], _, _ => none
  | (n,e) :: bs, j, a =>
    if j < n then readOne P (deferSteps a (keep e) j) (keep e)
    else seek bs (j-n) (deferSteps a (keep e) n)

private def linear : List E → ℕ → Origin K L → Option (Edge K L)
  | [], _, _ => none
  | e :: _, 0, a => readOne P a (keep e)
  | e :: es, j+1, a => linear es j (deferSteps a (keep e) 1)

private theorem run_linear (n : ℕ) (e : E) (xs : List E) (j : ℕ) (a : Origin K L) :
    linear P keep (List.replicate n e ++ xs) j a =
      if j < n then readOne P (deferSteps a (keep e) j) (keep e)
      else linear P keep xs (j-n) (deferSteps a (keep e) n) := by
  induction n generalizing a j with
  | zero => simp [deferSteps]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    cases j with
    | zero => rw [ite_eq_left (Nat.succ_pos n)]; rfl
    | succ j =>
      rw [linear, ih, skip_more, skip_more, Nat.succ_sub_succ_eq_sub]
      simp only [Nat.succ_lt_succ_iff]

private theorem seek_linear (bs : Blocks E) (j : ℕ) (a : Origin K L) :
    seek P keep bs j a = linear P keep (decode bs) j a := by
  induction bs generalizing a j with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨n, e⟩ := b
    change seek P keep ((n,e) :: bs) j a =
      linear P keep (List.replicate n e ++ decode bs) j a
    rw [seek, run_linear, ih]

/-- The first event may carry the whole first edge. Otherwise a
starting configuration is needed. The invariant is restored after
every event, whether the event was saved or reconstructed. -/
theorem seek_eq (see : Edge K L → E)
    (faithful : ∀ e, keep (see e) = some e ∨ keep (see e) = none)
    {c d : Config K L} {es : List (Edge K L)} {bs : Blocks E}
    (links : Linked P c es d) (encoded : decode bs = es.map see)
    (a : Origin K L) (ready : resolve P a = some c ∨ ∀ u, keep (see (c,u)) = some (c,u))
    (j : ℕ) : seek P keep bs j a = es[j]? := by
  rw [seek_linear, encoded]
  clear encoded bs
  induction es generalizing c a j with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨src, step, tail⟩ := links
    subst c
    have one : readOne P a (keep (see e)) = some e ∧
        resolve P (deferSteps a (keep (see e)) 1) = some e.2 := by
      rcases faithful e with saved | erased
      · rw [saved]
        exact ⟨rfl, rfl⟩
      · have live : resolve P a = some e.1 := by
          rcases ready with h | h
          · exact h
          · exact absurd ((h e.2).symm.trans erased) (Option.some_ne_none _)
        rw [erased]
        refine ⟨?_, ?_⟩
        · rw [readOne, live]
          change (Turing.TM2.step (fun i => compile (P i)) e.1).map (fun d => (e.1,d)) = some e
          rw [step]; rfl
        · unfold resolve at live ⊢
          dsimp only [deferSteps]
          rw [Function.iterate_succ_apply', live]
          exact step
    cases j with
    | zero => exact one.1
    | succ j =>
      rw [List.map_cons, linear, List.getElem?_cons_succ]
      exact ih (c := e.2) (a := deferSteps a (keep (see e)) 1) (j := j) tail (.inl one.2)

end HasseCounting.Stack.Replay.Restore

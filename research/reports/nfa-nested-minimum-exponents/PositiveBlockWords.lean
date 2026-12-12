import Mathlib

namespace PositiveBlockWords
variable {A : Type*}

inductive Phase where
  | cut | pad | dead
  deriving DecidableEq

instance : Fintype Phase where
  elems := {.cut,.pad,.dead}
  complete s := by cases s <;> simp

def next : Option A → Phase → Phase
  | none, .cut => .pad
  | none, .pad => .pad
  | some _, .pad => .cut
  | _, _ => .dead

def endPhase (w : List (Option A)) (s : Phase) : Phase :=
  w.foldl (fun s a => next a s) s

def inflate : List (ℕ×A) → List (Option A)
  | [] => []
  | (k,a)::bs => (none :: List.replicate k none) ++ some a :: inflate bs

@[simp] theorem dead_stays (w : List (Option A)) : endPhase w .dead = .dead := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> exact ih

/-- The deterministic gate accepts exactly the padded words. Block lengths
are encoded as k+1, so every padding block is nonempty. -/
theorem gate_iff (w : List (Option A)) :
    (endPhase w .cut = .cut ↔ ∃ bs, w=inflate bs) ∧
    (endPhase w .pad = .cut ↔
      ∃ k a bs, w=List.replicate k none ++ some a :: inflate bs) := by
  induction w with
  | nil =>
    constructor
    · constructor
      · intro _; exact ⟨[],rfl⟩
      · intro _; rfl
    · simp [endPhase]
  | cons letter w ih =>
    cases letter with
    | none =>
      constructor
      · change endPhase w .pad = .cut ↔ _
        rw [ih.2]
        constructor
        · rintro ⟨k,a,bs,h⟩
          exact ⟨(k,a)::bs,congrArg (none :: ·) h⟩
        · rintro ⟨bs,he⟩
          cases bs with
          | nil => simp [inflate] at he
          | cons b bs =>
            obtain ⟨k,a⟩ := b
            exact ⟨k,a,bs,(List.cons.inj he).2⟩
      · change endPhase w .pad = .cut ↔ _
        rw [ih.2]
        constructor
        · rintro ⟨k,a,bs,h⟩
          exact ⟨k+1,a,bs,congrArg (none :: ·) h⟩
        · rintro ⟨k,a,bs,h⟩
          cases k with
          | zero => simp at h
          | succ k => exact ⟨k,a,bs,(List.cons.inj h).2⟩
    | some x =>
      constructor
      · change endPhase w .dead = .cut ↔ _
        rw [dead_stays]
        simp only [reduceCtorEq,false_iff]
        rintro ⟨bs,h⟩
        cases bs with
        | nil => simp [inflate] at h
        | cons b bs => obtain ⟨k,a⟩ := b; simp [inflate] at h
      · change endPhase w .cut = .cut ↔ _
        rw [ih.1]
        constructor
        · rintro ⟨bs,h⟩
          exact ⟨0,x,bs,congrArg (some x :: ·) h⟩
        · rintro ⟨k,a,bs,h⟩
          cases k with
          | zero => exact ⟨bs,(List.cons.inj h).2⟩
          | succ k => simp [List.replicate_succ] at h

@[simp] theorem decoded_inflate (bs : List (ℕ×A)) :
    (inflate bs).filterMap id = bs.map Prod.snd := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨k,a⟩ := b
    change List.filterMap id ((none :: List.replicate k none) ++ some a :: inflate bs) = _
    simp
    exact ih

@[simp] theorem pad_profile (bs : List (ℕ×A)) :
    (inflate bs).map Option.isNone =
      (bs.map (fun b => b.1+1)).flatMap (fun n => List.replicate n true ++ [false]) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨k,a⟩ := b
    simp [inflate,ih,List.replicate_succ]

#print axioms gate_iff
#print axioms decoded_inflate
#print axioms pad_profile
end PositiveBlockWords

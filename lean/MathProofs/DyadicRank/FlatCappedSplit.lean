import MathProofs.DyadicRank.FlatSpoolWidth

/-! Factor a bounded run at its first refusal. The suffix starts
with the rejected command. No command after that one is charged. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
variable {A : ℕ} {a : Deck} {front rest : List Op}

def Stopped (A : ℕ) (a : Deck) : List Op → Prop
  | [] => True
  | op::_ => (preflight A a op).1.1 = false

def Cut (A : ℕ) (a : Deck) (front rest : List Op) :=
  (finiteRun A a front).1.1 = true ∧ Stopped A (finiteRun A a front).1.2 rest

theorem splitRun (A : ℕ) (a : Deck) (ops : List Op) :
    ∃ front rest, ops = front ++ rest ∧ Cut A a front rest := by
  induction ops generalizing a with
  | nil => exact ⟨[],[],rfl,rfl,trivial⟩
  | cons op ops ih =>
    rcases he : preflight A a op with ⟨⟨s,b⟩,k⟩
    cases s with
    | false =>
      refine ⟨[],op::ops,rfl,rfl,?_⟩
      change (preflight A a op).1.1 = false
      rw [he]
    | true =>
      obtain ⟨xs,ys,hp,hc⟩ := ih b
      refine ⟨op::xs,ys,congrArg (List.cons op) hp,?_⟩
      simp only [Cut,finiteRun,he]
      exact hc

theorem run_append (h : (finiteRun A a front).1.1 = true) (rest : List Op) :
    let u := finiteRun A a front
    let v := finiteRun A u.1.2 rest
    finiteRun A a (front ++ rest) = (v.1,u.2+v.2) := by
  induction front generalizing a with
  | nil =>
    simp only [List.nil_append,finiteRun,Nat.zero_add]
  | cons op ops ih =>
    rcases he : preflight A a op with ⟨⟨s,b⟩,k⟩
    cases s with
    | false =>
      simp only [finiteRun,he] at h
      cases h
    | true =>
      simp only [finiteRun,he] at h
      simp only [List.cons_append,finiteRun,he,ih h,Nat.add_assoc]

theorem positive_parts (h : positive (front ++ rest)) : positive front ∧ positive rest := by
  induction front with
  | nil => exact ⟨trivial,h⟩
  | cons op ops ih =>
    cases op with
    | drop => exact ih h
    | put w x =>
      obtain ⟨hf,hr⟩ := ih h.2
      exact ⟨⟨h.1,hf⟩,hr⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool

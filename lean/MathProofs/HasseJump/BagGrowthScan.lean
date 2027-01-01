import MathProofs.HasseJump.BagGrowthPrefix

/-! # Reducing a width decision to consecutive widths

A question contains only a budget and an incidence order. Its promise
states that the budget was the preceding width, floored at two.
The underlying source and the position witnessing this fact are absent
from the question code. On rejection at the input budget the cursor
stays put, so a strict fold repeats that very question.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Growth
open HasseTreedepth Param Transfer.Traversal

abbrev Input := {q : Question // ∃ (P : ShortOrder) (r : ℕ),
  q.1 = score P r ∧ q.2 = lifted P (r+1)}

instance inputCode : Code Input := Code.via Subtype.val Subtype.val_injective

def problem : ParamProblem where
  I := Input
  size := csize
  param q := q.val.1
  Yes q := actual q.val.2 ≤ q.val.1

theorem window (q : Input) :
    2 ≤ q.val.1 ∧ q.val.1 ≤ max 2 (actual q.val.2) ∧
      max 2 (actual q.val.2) ≤ q.val.1 + 1 := by
  obtain ⟨P,r,hi,hq⟩ := q.property
  rw [hi,hq]
  exact ⟨le_max_left _ _,monotone_score P (Nat.le_succ r),step_bound P r⟩

abbrev Raw := Question × ℕ × ℕ
abbrev Cursor := {s : Raw // s.2.2 = score s.1.2 s.2.1}

instance cursorCode : Code Cursor := Code.via Subtype.val Subtype.val_injective

def start (q : Question) : Cursor := ⟨(q,0,2),(initial_score q.2).symm⟩

def probe (s : Cursor) : Input :=
  ⟨(s.val.2.2,lifted s.val.1.2 (s.val.2.1+1)),s.val.1.2,s.val.2.1,s.property,rfl⟩

def Answers (d : Input → Bool) := ∀ q, d q = true ↔ actual q.val.2 ≤ q.val.1

def updated (s : Raw) (yes : Bool) := if yes then s.2.2 else s.2.2 + 1

def commit (s : Raw) (yes : Bool) : Raw :=
  let i := updated s yes
  if i ≤ s.1.1 then (s.1,s.2.1+1,i) else s

variable {d : Input → Bool}

theorem updated_eq (ok : Answers d) (s : Cursor) :
    updated s.val (d (probe s)) = score s.val.1.2 (s.val.2.1+1) := by
  obtain ⟨room,lo,hi⟩ := window (probe s)
  change 2 ≤ s.val.2.2 at room
  change s.val.2.2 ≤ score s.val.1.2 (s.val.2.1+1) at lo
  change score s.val.1.2 (s.val.2.1+1) ≤ s.val.2.2 + 1 at hi
  have eq : d (probe s) = true ↔ score s.val.1.2 (s.val.2.1+1) ≤ s.val.2.2 := by
    rw [ok (probe s),score,max_le_iff,and_iff_right room] <;> rfl
  unfold updated
  split
  · exact le_antisymm lo (eq.mp (by assumption))
  · rename_i no
    have := not_le.mp (mt eq.mpr no)
    omega

def tick (ok : Answers d) (s : Cursor) : Cursor :=
  ⟨commit s.val (d (probe s)),by
    simp only [commit,updated_eq ok]
    split
    · rfl
    · exact s.property⟩

theorem tick_eq (ok : Answers d) (s : Cursor) :
    (tick ok s).val =
      if score s.val.1.2 (s.val.2.1+1) ≤ s.val.1.1 then
        (s.val.1,s.val.2.1+1,score s.val.1.2 (s.val.2.1+1)) else s.val := by
  change commit s.val (d (probe s)) = _
  simp only [commit,updated_eq ok]

/-- Either the cursor has advanced at every tick or one more vertex
would exceed the budget. This holds also on budgets below two. -/
theorem progress (ok : Answers d) (q : Question) (j : ℕ) :
    let s := ((tick ok)^[j] (start q)).val
    s.1 = q ∧ s.2.1 ≤ j ∧ s.2.2 ≤ max 2 q.1 ∧
      (s.2.1 = j ∨ q.1 < score q.2 (s.2.1+1)) := by
  induction j with
  | zero => exact ⟨rfl,le_rfl,le_max_left _ _,.inl rfl⟩
  | succ j ih =>
    obtain ⟨same,le,cap,alt⟩ := ih
    simp only [Function.iterate_succ_apply',tick_eq,same]
    split
    · rename_i yes
      exact ⟨rfl,Nat.succ_le_succ le,yes.trans (le_max_right _ _),
        .inl (congrArg Nat.succ (alt.resolve_right (not_lt.mpr yes)))⟩
    · rename_i no
      exact ⟨same,Nat.le_succ_of_le le,cap,.inr (not_le.mp no)⟩

def steps (q : Question) := List.range q.2.val.code.N

def scan (ok : Answers d) (q : Question) :=
  (steps q).foldl (fun s _ => tick ok s) (start q)

def finish (s : Cursor) := decide (s.val.2.1 = s.val.1.2.val.code.N)

def check (ok : Answers d) (q : Question) := finish (scan ok q)

theorem scan_spec (ok : Answers d) (q : Question) :
    let n := q.2.val.code.N
    let s := (scan ok q).val
    s.1 = q ∧ s.2.1 ≤ n ∧ s.2.2 ≤ max 2 q.1 ∧
      (s.2.1 = n ∨ q.1 < score q.2 (s.2.1+1)) := by
  simp only [scan,steps,fold_ticks,List.length_range]
  exact progress ok q _

theorem correct (ok : Answers d) : Correct (check ok) := by
  intro k room P
  let s := scan ok (k,P)
  obtain ⟨same,le,cap,alt⟩ := scan_spec ok (k,P)
  change decide (s.val.2.1 = s.val.1.2.val.code.N) = true ↔ _
  change s.val.1 = (k,P) at same
  rw [decide_eq_true_eq,same,← full_iff P room]
  constructor
  · intro reached
    have eq := s.property
    rw [same,reached] at eq
    exact eq.ge.trans (cap.trans (max_le room le_rfl))
  · intro fits
    by_contra missed
    have next : s.val.2.1+1 ≤ P.val.code.N := Nat.lt_of_le_of_ne le missed
    exact (not_lt.mpr ((monotone_score P next).trans fits)) (alt.resolve_left missed)

end HasseJump.Frontier.Exact.Incidence.Coded.Growth

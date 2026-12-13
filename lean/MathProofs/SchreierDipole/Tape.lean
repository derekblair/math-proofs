import MathProofs.SchreierDipole.Balance

/-! Record the shore, integral site and accumulated vertical flow at every
step. The only branch sensitive to the group is a same-site collision. -/
namespace SchreierDipole

structure State where
  right : Bool
  site : Site
  flow : SumRow

namespace State

def initial : State := ⟨false, (0, 0), .empty⟩

def step (s : State) (c : ℕ) : State :=
  match c with
  | 0 => ⟨!s.right, s.site, s.flow⟩
  | 1 => ⟨!s.right, if s.right then s.site - (1, 0) else s.site + (1, 0), s.flow⟩
  | _ + 2 =>
    if s.right then
      let p := s.site - (0, 1)
      ⟨false, p, s.flow.plus (SumRow.unit p).minus⟩
    else ⟨true, s.site + (0, 1), s.flow.plus (.unit s.site)⟩

def trace (s : State) : List ℕ → List State
  | [] => []
  | c :: w => s :: (s.step c).trace w

def finish (s : State) : List ℕ → State
  | [] => s
  | c :: w => (s.step c).finish w

/-- Candidate rows are compared up to sign by exact cancellation. -/
def separated (safe : Site → Prop) [DecidablePred safe] (rows : List SumRow) (s t : State) : Bool :=
  (s.right != t.right) ||
  (decide (safe (s.site - t.site)) &&
    (s.site != t.site || rows.any fun r =>
      let d := s.flow.plus t.flow.minus
      d.matchesRow r.expand || d.matchesRow r.expand.minus))

def pairs (safe : Site → Prop) [DecidablePred safe] (rows : List SumRow) : List State → Bool
  | [] => true
  | s :: l => l.all (separated safe rows s) && pairs safe rows l

variable {S F : Type*} [AddCommGroup F] {E : Vertex S → Vertex S → Prop}
    {safe : Site → Prop} (g : Grid S F E safe)

def read (s : State) : Vertex S := (s.right, g.sheet s.site (s.flow.eval g.lamp))

theorem step_edge (s : State) (c : ℕ) : E (s.read g) ((s.step c).read g) := by
  rcases s with ⟨b, p, f⟩
  match c, b with
  | 0, false => exact g.stay _ _
  | 0, true => exact g.symm (g.stay _ _)
  | 1, false => exact g.east _ _
  | 1, true =>
    apply g.symm
    have h := g.east (p - (1, 0)) (f.eval g.lamp)
    rw [sub_add_cancel] at h
    exact h
  | _ + 2, false => simpa [read, step] using g.north p (f.eval g.lamp)
  | _ + 2, true =>
    apply g.symm
    have h := g.north (p - (0, 1))
      (f.eval g.lamp + -g.lamp (p - (0, 1)))
    rw [sub_add_cancel, add_assoc, neg_add_cancel, add_zero] at h
    simpa [read, step] using h

theorem walk (s : State) (w : List ℕ) :
    Walk E (s.read g) ((s.trace w).map (read g)) ((s.finish w).read g) := by
  induction w generalizing s with
  | nil => exact .nil _
  | cons c w ih => exact .cons (step_edge g s c) (ih _)

@[simp] theorem length_trace (s : State) (w : List ℕ) : (s.trace w).length = w.length := by
  induction w generalizing s <;> simp [trace, *]

variable [DecidablePred safe] {rows : List SumRow}
    (hr : ∀ r ∈ rows, r.eval g.face ≠ 0)

include hr in
theorem separated_ne {s t : State} (h : separated safe rows s t) : s.read g ≠ t.read g := by
  intro he
  obtain ⟨hb, hs⟩ := Prod.mk.inj he
  simp only [separated, hb, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hp, hf⟩ := g.separate h.1 hs
  have hc := h.2
  simp only [hp, bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.or_eq_true] at hc
  obtain ⟨r, hm, ha | ha⟩ := hc
  · apply hr r hm
    have ha' := SumRow.eval_of_match g.lamp ha
    simpa [hf, SumRow.eval_expand] using ha'.symm
  · apply hr r hm
    have ha' := SumRow.eval_of_match g.lamp ha
    simpa [hf, SumRow.eval_expand] using ha'.symm

include hr in
theorem nodup {l : List State} (h : pairs safe rows l) : (l.map (read g)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons s l ih =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    refine List.nodup_cons.mpr ⟨?_, ih h₂⟩
    intro hm
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
    exact separated_ne g hr (List.all_eq_true.mp h₁ _ ht) he.symm

end State

structure Tape where
  word : List ℕ
  close : SumRow
  rows : List SumRow

def Tape.validOn (t : Tape) (safe : Site → Prop) [DecidablePred safe] (n : ℕ) : Bool :=
  let z := State.initial.finish t.word
  t.word.length == n && !z.right && z.site == (0, 0) &&
    z.flow.matchesRow t.close.expand && State.pairs safe t.rows (State.initial.trace t.word)

def Tape.valid (t : Tape) (n : ℕ) := t.validOn Near n

theorem Tape.sound {S F : Type*} [AddCommGroup F] {E : Vertex S → Vertex S → Prop}
    {safe : Site → Prop} [DecidablePred safe] (g : Grid S F E safe) {n : ℕ} {t : Tape} (h : t.validOn safe n)
    (hc : t.close.eval g.face = 0) (hr : ∀ r ∈ t.rows, r.eval g.face ≠ 0) : Simple E n := by
  simp only [validOn, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hl, hb⟩, hp⟩, he⟩, hd⟩ := h
  have hw := State.walk g .initial t.word
  have hf := SumRow.eval_of_match g.lamp he
  rw [SumRow.eval_expand, hc] at hf
  have hs : (State.initial.finish t.word).read g = State.initial.read g := by
    unfold State.read
    rw [hb, hp, hf]
    simp [State.initial]
  rw [hs] at hw
  exact ⟨_, _, hw, State.nodup g hr hd, by simpa using hl⟩

end SchreierDipole

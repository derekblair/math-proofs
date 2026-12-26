import MathProofs.ATSPCore.CellMachine
import MathProofs.ATSPCore.CellRename
import Mathlib.Tactic.Ring

/-! One enumeration level on cells. The body runs once for each element of a
list, in the order of the list, while nothing has been found. A forward pass
marks the first pending element in a one-hot cursor, so the body reads the
current element from the cursor cells and no address arithmetic arises. The
body may set the hit cell, which stops this level and every level around it.
A level is the building block of a mixed-radix enumeration: nesting the levels
enumerates a product of lists with code and cells linear in each factor. -/
namespace ATSPCore.Cells
open Finset

/-- The cells of one level: the pending elements, the cursor, a seen flag and the
continue flag. -/
structure Level (A α : Type) where
  wait : α → A
  cur : α → A
  seen : A
  go : A

variable {A α : Type} [DecidableEq A]

variable {B : Type} [DecidableEq B]

/-- The cells a renamed command writes are the renamed written cells. -/
lemma mem_writes_rename (f : A → B) (p : Cmd A) (z : B) :
    z ∈ (p.rename f).writes ↔ ∃ z' ∈ p.writes, f z' = z := by
  induction p generalizing z with
  | nop => simp [Cmd.rename, Cmd.writes]
  | gate g a b c =>
    simp only [Cmd.rename, Cmd.writes, Finset.mem_singleton]
    constructor
    · intro h
      exact ⟨c, rfl, h.symm⟩
    · rintro ⟨z', rfl, e⟩
      exact e.symm
  | seq p q ihp ihq =>
    constructor
    · intro h
      have h₁ : z ∈ (p.rename f).writes ∪ (q.rename f).writes := h
      rcases Finset.mem_union.mp h₁ with h | h
      · obtain ⟨z', hz', e⟩ := ihp z |>.mp h
        refine ⟨z', ?_, e⟩
        simp only [Cmd.writes, Finset.mem_union]
        exact Or.inl hz'
      · obtain ⟨z', hz', e⟩ := ihq z |>.mp h
        refine ⟨z', ?_, e⟩
        simp only [Cmd.writes, Finset.mem_union]
        exact Or.inr hz'
    · rintro ⟨z', hz', e⟩
      simp only [Cmd.writes, Finset.mem_union] at hz'
      rcases hz' with hz' | hz'
      · exact Finset.mem_union.mpr (Or.inl (ihp z |>.mpr ⟨z', hz', e⟩))
      · exact Finset.mem_union.mpr (Or.inr (ihq z |>.mpr ⟨z', hz', e⟩))
  | test a p q ihp ihq =>
    constructor
    · intro h
      have h₁ : z ∈ (p.rename f).writes ∪ (q.rename f).writes := h
      rcases Finset.mem_union.mp h₁ with h | h
      · obtain ⟨z', hz', e⟩ := ihp z |>.mp h
        refine ⟨z', ?_, e⟩
        simp only [Cmd.writes, Finset.mem_union]
        exact Or.inl hz'
      · obtain ⟨z', hz', e⟩ := ihq z |>.mp h
        refine ⟨z', ?_, e⟩
        simp only [Cmd.writes, Finset.mem_union]
        exact Or.inr hz'
    · rintro ⟨z', hz', e⟩
      simp only [Cmd.writes, Finset.mem_union] at hz'
      rcases hz' with hz' | hz'
      · exact Finset.mem_union.mpr (Or.inl (ihp z |>.mpr ⟨z', hz', e⟩))
      · exact Finset.mem_union.mpr (Or.inr (ihq z |>.mpr ⟨z', hz', e⟩))
  | loop k a p ih =>
    constructor
    · intro h
      have h₁ : z ∈ (p.rename f).writes := h
      obtain ⟨z', hz', e⟩ := ih z |>.mp h₁
      exact ⟨z', hz', e⟩
    · rintro ⟨z', hz', e⟩
      exact ih z |>.mpr ⟨z', hz', e⟩

/-- The cells a level owns. -/
def Level.cells (L : Level A α) (l : List α) : Finset A :=
  (l.map L.wait).toFinset ∪ (l.map L.cur).toFinset ∪ {L.seen, L.go}

/-- The cells of a level are apart from each other, from the hit cell and from
every cell the body writes. -/
structure Level.Apart (L : Level A α) (hit : A) (body : Cmd A) (l : List α) : Prop where
    nodup : l.Nodup
    wait : Function.Injective L.wait
    cur : Function.Injective L.cur
    cross : ∀ x y, L.wait x ≠ L.cur y
    flags : ∀ x, L.wait x ≠ L.seen ∧ L.cur x ≠ L.seen ∧ L.wait x ≠ L.go ∧ L.cur x ≠ L.go
    apart : L.seen ≠ L.go
    hitCells : hit ≠ L.seen ∧ hit ≠ L.go
    fromHit : ∀ x, hit ≠ L.wait x ∧ hit ≠ L.cur x
    body : ∀ z ∈ body.writes, ∀ x, z ≠ L.wait x ∧ z ≠ L.cur x ∧ z ≠ L.seen ∧ z ≠ L.go

/-- The disjunction of the memberships of the pending list. -/
lemma any_mem_of [DecidableEq α] (l rest : List α) (h : ∀ x ∈ rest, x ∈ l) :
    (l.any fun x => decide (x ∈ rest)) = decide (rest ≠ []) := by
  cases rest with
  | nil => simp
  | cons x rest =>
    have hm : (l.any fun y => decide (y ∈ x :: rest)) = true :=
      List.any_eq_true.mpr ⟨x, h x (List.mem_cons_self ..), by simp⟩
    rw [hm]
    simp

/-- Mark the first pending element in the cursor. -/
def Level.pick (L : Level A α) (l : List α) : Cmd A :=
  .seq (put false L.seen) (each l fun x =>
    .seq (.gate (fun p q => p && !q) (L.wait x) L.seen (L.cur x))
      (.gate (· || ·) L.seen (L.wait x) L.seen))

/-- Retire the cursor from the pending elements. -/
def Level.retire (L : Level A α) (l : List α) : Cmd A :=
  each l fun x => .gate (fun p q => p && !q) (L.wait x) (L.cur x) (L.wait x)

/-- Continue while an element is pending and nothing has been found. -/
def Level.again (L : Level A α) (l : List α) (hit : A) : Cmd A :=
  .seq (orInto L.go l L.wait) (.gate (fun g f => g && !f) L.go hit L.go)

/-- The body for the cursor, then the retirement and the decision. -/
def Level.step (L : Level A α) (l : List α) (hit : A) (body : Cmd A) : Cmd A :=
  .seq (L.pick l) (.seq body (.seq (L.retire l) (L.again l hit)))

/-- The pending elements, one pass while nothing has been found. -/
def Level.scan (L : Level A α) (k : ℕ) (l : List α) (hit : A) (body : Cmd A) : Cmd A :=
  .loop k L.go (L.step l hit body)

/-- Mark every element pending and scan once. -/
def Level.run (L : Level A α) (k : ℕ) (l : List α) (hit : A) (body : Cmd A) : Cmd A :=
  .seq (each l fun x => put true (L.wait x))
    (.seq (put false L.seen) (.seq (L.again l hit) (L.scan k l hit body)))

section Writes

/-- A gate writes its value into one cell and leaves the rest alone. -/
theorem run_gate (f : Bool → Bool → Bool) (a b c : A) (s : Store A) :
    ∃ s', Runs (Cmd.gate f a b c) s s' 1 ∧ s' c = f (s a) (s b) ∧ ∀ z, z ≠ c → s' z = s z :=
  ⟨Function.update s c (f (s a) (s b)), Runs.gate _ _ _ _ s, Function.update_self _ _ _,
    fun _ hz => Function.update_of_ne hz _ _⟩

/-- A constant gate writes its value into one cell and leaves the rest alone. -/
theorem run_put_into (v : Bool) (c : A) (s : Store A) :
    ∃ s', Runs (put v c) s s' 1 ∧ s' c = v ∧ ∀ z, z ≠ c → s' z = s z :=
  ⟨Function.update s c v, run_put v c s, Function.update_self _ _ _, fun _ hz => Function.update_of_ne hz _ _⟩

/-- Updating another cell keeps the value. -/
lemma upd_ne (s : Store A) (c z : A) (v : Bool) (h : z ≠ c) : Function.update s c v z = s z :=
  Function.update_of_ne h v s

/-- The hit cell is not a cell of the level. -/
lemma Level.Apart.hit_not_mem {L : Level A α} {hit : A} {body : Cmd A} {l : List α}
    (ap : L.Apart hit body l) : hit ∉ L.cells l := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨y, hy, ey⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact (ap.fromHit y).1 ey.symm
    · obtain ⟨y, hy, ey⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact (ap.fromHit y).2 ey.symm
  · rcases Finset.mem_insert.mp h with e | e
    · exact ap.hitCells.1 e
    · exact ap.hitCells.2 (Finset.mem_singleton.mp e)

lemma Level.pick_writes (L : Level A α) (l : List α) :
    (L.pick l).writes ⊆ {L.seen} ∪ (l.map L.cur).toFinset := by
  intro z hz
  have h₁ : z ∈ (put false L.seen).writes ∪ (each l fun x =>
      .seq (Cmd.gate (fun p q => p && !q) (L.wait x) L.seen (L.cur x))
        (Cmd.gate (· || ·) L.seen (L.wait x) L.seen)).writes := hz
  rcases Finset.mem_union.mp h₁ with h | h
  · exact Finset.mem_union.mpr (Or.inl h)
  · obtain ⟨x, hx, h⟩ := mem_writes_each.mp h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨x, hx, (Finset.mem_singleton.mp h).symm⟩)))
    · exact Finset.mem_union.mpr (Or.inl h)

lemma Level.retire_writes (L : Level A α) (l : List α) :
    (L.retire l).writes ⊆ (l.map L.wait).toFinset := by
  intro z hz
  obtain ⟨x, hx, h⟩ := mem_writes_each.mp hz
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, (Finset.mem_singleton.mp h).symm⟩)

lemma Level.again_writes (L : Level A α) (l : List α) (hit : A) :
    (L.again l hit).writes ⊆ {L.go} := by
  intro z hz
  have h₁ : z ∈ (orInto L.go l L.wait).writes ∪
    (Cmd.gate (fun g f => g && !f) L.go hit L.go).writes := hz
  rcases Finset.mem_union.mp h₁ with h | h
  · exact Finset.mem_singleton.mpr (mem_writes_orInto.mp h)
  · exact h

/-- Membership of a pending cell among the cells of the level. -/
lemma Level.wait_mem_cells (L : Level A α) {l : List α} {x : α} (hx : x ∈ l) :
    L.wait x ∈ L.cells l :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨x, hx, rfl⟩)))))

/-- Membership of a cursor cell among the cells of the level. -/
lemma Level.cur_mem_cells (L : Level A α) {l : List α} {x : α} (hx : x ∈ l) :
    L.cur x ∈ L.cells l :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨x, hx, rfl⟩)))))

/-- Membership of the seen flag among the cells of the level. -/
lemma Level.seen_mem_cells (L : Level A α) (l : List α) : L.seen ∈ L.cells l :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))

/-- Membership of the continue flag among the cells of the level. -/
lemma Level.go_mem_cells (L : Level A α) (l : List α) : L.go ∈ L.cells l :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))

/-- The cells of a level: a pending cell, a cursor cell or one of the two flags. -/
lemma Level.mem_cells_iff (L : Level A α) (l : List α) (z : A) :
    z ∈ L.cells l ↔ (∃ x ∈ l, L.wait x = z) ∨ (∃ x ∈ l, L.cur x = z) ∨ z = L.seen ∨ z = L.go := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨x, hx, e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact Or.inl ⟨x, hx, e⟩
      · obtain ⟨x, hx, e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact Or.inr (Or.inl ⟨x, hx, e⟩)
    · rcases Finset.mem_insert.mp h with e | e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp e)))
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | rfl | rfl)
    · exact Level.wait_mem_cells L hx
    · exact Level.cur_mem_cells L hx
    · exact Level.seen_mem_cells L l
    · exact Level.go_mem_cells L l

lemma Level.step_writes (L : Level A α) (l : List α) (hit : A) (body : Cmd A) :
    (L.step l hit body).writes ⊆ L.cells l ∪ body.writes := by
  intro z hz
  have h₁ : z ∈ (L.pick l).writes ∪ (body.writes ∪ ((L.retire l).writes ∪ (L.again l hit).writes)) :=
    hz
  have inCells (h : z ∈ L.cells l) : z ∈ L.cells l ∪ body.writes := Finset.mem_union.mpr (Or.inl h)
  have seen : z = L.seen → z ∈ L.cells l := fun e =>
    Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl e)))
  have go : z ∈ {L.go} → z ∈ L.cells l := fun h =>
    Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr h)))
  have waits : z ∈ (l.map L.wait).toFinset → z ∈ L.cells l := fun h =>
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))
  have curs : z ∈ (l.map L.cur).toFinset → z ∈ L.cells l := fun h =>
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))
  rcases Finset.mem_union.mp h₁ with h | h
  · rcases Finset.mem_union.mp ((Level.pick_writes L l) h) with h | h
    · exact inCells (seen (Finset.mem_singleton.mp h))
    · exact inCells (curs h)
  · rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union.mpr (Or.inr h)
    · rcases Finset.mem_union.mp h with h | h
      · exact inCells (waits ((Level.retire_writes L l) h))
      · exact inCells (go ((Level.again_writes L l hit) h))

lemma Level.scan_writes (L : Level A α) (k : ℕ) (l : List α) (hit : A) (body : Cmd A) :
    (L.scan k l hit body).writes ⊆ L.cells l ∪ body.writes :=
  Level.step_writes L l hit body

/-- A level writes only its own cells and the cells of its body. -/
lemma Level.run_writes (L : Level A α) (k : ℕ) (l : List α) (hit : A) (body : Cmd A) :
    (L.run k l hit body).writes ⊆ L.cells l ∪ body.writes := by
  intro z hz
  have h₁ : z ∈ (each l fun x => put true (L.wait x)).writes ∪
    ((put false L.seen).writes ∪ ((L.again l hit).writes ∪ (L.scan k l hit body).writes)) := hz
  have inCells (h : z ∈ L.cells l) : z ∈ L.cells l ∪ body.writes := Finset.mem_union.mpr (Or.inl h)
  have seen : z = L.seen → z ∈ L.cells l := fun e =>
    Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl e)))
  have go : z ∈ {L.go} → z ∈ L.cells l := fun h =>
    Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr h)))
  have waits : z ∈ (l.map L.wait).toFinset → z ∈ L.cells l := fun h =>
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))
  rcases Finset.mem_union.mp h₁ with h | h
  · obtain ⟨x, hx, h⟩ := mem_writes_each.mp h
    exact inCells (waits (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, (Finset.mem_singleton.mp h).symm⟩)))
  · rcases Finset.mem_union.mp h with h | h
    · exact inCells (seen (Finset.mem_singleton.mp h))
    · rcases Finset.mem_union.mp h with h | h
      · exact inCells (go ((Level.again_writes L l hit) h))
      · exact Level.scan_writes L k l hit body h

end Writes

section Simulation
variable [DecidableEq α]

/-- The first mark depends on the marks of the list only. -/
lemma firstMark_congr (p q : α → Bool) : ∀ (seen : Bool) (u : α) (l : List α),
    (∀ y ∈ l, p y = q y) → firstMark p l seen u = firstMark q l seen u
  | _, _, [], _ => rfl
  | seen, u, w :: l, h => by
      simp only [firstMark]
      rw [h w (List.mem_cons_self ..),
        firstMark_congr p q _ u l fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The cells a level rewrites after its body: the pending row and the two flags. -/
def Level.rest (L : Level A α) (l : List α) : Finset A :=
  (l.map L.wait).toFinset ∪ {L.seen, L.go}

omit [DecidableEq α] in
lemma Level.wait_mem_rest (L : Level A α) {l : List α} {x : α} (hx : x ∈ l) :
    L.wait x ∈ L.rest l :=
  Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)))

omit [DecidableEq α] in
lemma Level.seen_mem_rest (L : Level A α) (l : List α) : L.seen ∈ L.rest l :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))

omit [DecidableEq α] in
lemma Level.go_mem_rest (L : Level A α) (l : List α) : L.go ∈ L.rest l :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))

omit [DecidableEq α] in
/-- The rest cells are cells of the level. -/
lemma Level.rest_subset (L : Level A α) (l : List α) : L.rest l ⊆ L.cells l := by
  intro z hz
  rcases Finset.mem_union.mp hz with h | h
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))
  · exact Finset.mem_union.mpr (Or.inr h)

/-- One pass over the pending elements: the body runs for each of them in turn while
nothing has been found. The invariant is the pending suffix, a clear hit cell and a
set continue flag. Every cell outside the level, the body's writes and the hit cell
keeps its value, and `R` is preserved. When the body finds something, the pass stops
and the final store agrees with the body's end store outside the rest cells, so
whatever the body established (`W`) survives. -/
theorem Level.scan_sim (L : Level A α) (hit : A) (body : Cmd A) (Q : α → Prop) (T : ℕ)
    (R W : Store A → Prop) (l : List α) (ap : L.Apart hit body l)
    (hR : ∀ s s', (∀ z, z ∉ L.cells l → z ∉ body.writes → z ≠ hit → s' z = s z) → R s → R s')
    (hbody : ∀ x ∈ l, ∀ s : Store A, R s → s hit = false →
      (∀ y ∈ l, s (L.cur y) = decide (y = x)) →
      ∃ s' t, Runs body s s' t ∧ (s' hit = true ∨ Q x) ∧ (s' hit = true → W s') ∧ t ≤ T) :
    ∀ (pre rest : List α), pre ++ rest = l → ∀ k, rest.length ≤ k → ∀ s : Store A,
      R s → s hit = false → (∀ y ∈ l, s (L.wait y) = decide (y ∈ rest)) →
      s L.go = decide (rest ≠ []) →
      ∃ s' u, Runs (L.scan k l hit body) s s' u ∧
        (s' hit = true ∨ ∀ x ∈ rest, Q x) ∧
        (s' hit = true → ∃ s₂, W s₂ ∧ ∀ z, z ∉ L.rest l → s' z = s₂ z) ∧
        (∀ z, z ∉ L.cells l → z ∉ body.writes → z ≠ hit → s' z = s z) ∧ R s' ∧
        u ≤ (rest.length + 1) * (T + 5 * l.length + 5) := by
  intro pre rest
  induction rest generalizing pre with
  | nil =>
    intro hl k hk s hRs hhit hw hg
    have hgo : s L.go = false := by rw [hg]; simp
    exact ⟨s, 1, Runs.exit hgo, Or.inr (by simp), fun h => Bool.noConfusion (h.symm.trans hhit),
      fun z _ _ _ => rfl, hRs,
      le_trans (by omega : 1 ≤ T + 5 * l.length + 5) (Nat.le_mul_of_pos_left _ (by omega))⟩
  | cons x rest ih =>
    intro hl k hk s hRs hhit hw hg
    have hg₁ : s L.go = true := by rw [hg]; simp
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hk' : rest.length ≤ k := by simp at hk; omega
    have nd : l.Nodup := ap.nodup
    have nd' : (pre ++ x :: rest).Nodup := hl ▸ nd
    have xr : x ∉ rest := (List.nodup_cons.mp (List.nodup_append.mp nd').2.1).1
    have hlen : 1 ≤ l.length := List.length_pos_of_mem (hl ▸ List.mem_append_right pre
      (List.mem_cons.mpr (Or.inl rfl)))
    have hlen' : (x :: rest).length + 1 = rest.length + 1 + 1 := by simp
    -- the pick
    obtain ⟨s₁, r₁, seen₁, cur₁, keep₁⟩ := each_first l L.wait L.cur L.seen nd ap.cur
      (fun u v => Ne.symm (ap.cross v u)) (fun u => (ap.flags u).2.1) (fun u => (ap.flags u).1)
      (Function.update s L.seen false)
    have keep₀ (z : A) (hz : z ≠ L.seen) (hc : ∀ u ∈ l, z ≠ L.cur u) : s₁ z = s z := by
      rw [keep₁ z hz (fun u hu => Ne.symm (hc u hu)), Function.update_of_ne hz _ _]
    have curx (u : α) (hu : u ∈ l) : s₁ (L.cur u) = decide (u = x) := by
      rw [cur₁ u hu, Function.update_self _ _ _, ← hl]
      rw [firstMark_congr _ (fun y => decide (y ∈ x :: rest)) false u (pre ++ x :: rest)
        (fun y hy => (by rw [Function.update_of_ne (ap.flags y).1 _ _] :
          Function.update s L.seen false (L.wait y) = s (L.wait y)).trans (hw y (hl ▸ hy)))]
      rw [firstMark_head pre (x :: rest) nd' u]
      rcases eq_or_ne u x with rfl | eu
      · simp
      · simp [eu, Ne.symm eu]
    have hit₁ : s₁ hit = false :=
      (keep₀ hit ap.hitCells.1 fun u _ => (ap.fromHit u).2).trans hhit
    have wait₁ (y : α) (hy : y ∈ l) : s₁ (L.wait y) = s (L.wait y) :=
      keep₀ _ (ap.flags y).1 fun u _ => ap.cross y u
    have R₁ : R s₁ :=
      hR s s₁ (fun z hz _ _ => keep₀ z (fun e => hz (by subst e; exact Level.seen_mem_cells L l))
        fun u hu => fun e => hz (by subst e; exact Level.cur_mem_cells L hu)) hRs
    -- the body
    obtain ⟨s₂, t₂, r₂, res, W₂, le₂⟩ :=
      hbody x (hl ▸ List.mem_append_right pre (List.mem_cons.mpr (Or.inl rfl))) s₁ R₁ hit₁
        (fun y hy => curx y hy)
    have frame₂ (z : A) (hz : z ∉ body.writes) : s₂ z = s₁ z := r₂.frame hz
    have waitnw (y : α) : L.wait y ∉ body.writes := fun hz => (ap.body _ hz y).1 rfl
    have curnw (y : α) : L.cur y ∉ body.writes := fun hz => (ap.body _ hz y).2.1 rfl
    have R₂ : R s₂ := hR s₁ s₂ (fun z _ hz _ => frame₂ z hz) R₁
    -- retire the cursor
    obtain ⟨s₃, r₃, val₃, keep₃⟩ := each_gates l (fun _ p q => p && !q) L.wait L.cur L.wait nd
      (fun y hy z hz ne => ⟨fun e => ne (ap.wait e), fun e => ne (ap.wait e), ap.cross y z⟩) s₂
    have wait₃ (y : α) (hy : y ∈ l) : s₃ (L.wait y) = decide (y ∈ rest) := by
      rw [val₃ y hy]
      have hw₁ : s₂ (L.wait y) = decide (y ∈ x :: rest) :=
        ((frame₂ _ (waitnw y)).trans (wait₁ y hy)).trans (hw y hy)
      have hc₁ : s₂ (L.cur y) = decide (y = x) := (frame₂ _ (curnw y)).trans (curx y hy)
      rw [hw₁, hc₁]
      rcases eq_or_ne y x with rfl | e
      · simp [xr]
      · simp [e]
    have hit₃ : s₃ hit = s₂ hit := keep₃ hit fun y _ => Ne.symm (ap.fromHit y).1
    -- decide whether to continue
    obtain ⟨s₄, r₄, go₄, keep₄⟩ := run_orInto L.go l L.wait (fun y hy => (ap.flags y).2.2.1) s₃
    have any₄ : l.any (fun y => s₃ (L.wait y)) = decide (rest ≠ []) := by
      rw [any_eq_of (fun y hy => wait₃ y hy)]
      exact any_mem_of l rest fun y hy =>
        hl ▸ List.mem_append_right pre (List.mem_cons_of_mem x hy)
    have r₅ : Runs (Cmd.gate (fun g f => g && !f) L.go hit L.go) s₄
        (Function.update s₄ L.go (s₄ L.go && !s₄ hit)) 1 := Runs.gate _ _ _ _ s₄
    have hit₄ : s₄ hit = s₂ hit := (keep₄ hit ap.hitCells.2).trans hit₃
    have go₅ : Function.update s₄ L.go (s₄ L.go && !s₄ hit) L.go = (decide (rest ≠ []) && !s₂ hit) := by
      rw [Function.update_self _ _ _, go₄, any₄, hit₄]
    have hit₅ : Function.update s₄ L.go (s₄ L.go && !s₄ hit) hit = s₂ hit := by
      rw [Function.update_of_ne ap.hitCells.2 _ _, hit₄]
    have wait₅ (y : α) : Function.update s₄ L.go (s₄ L.go && !s₄ hit) (L.wait y) = s₃ (L.wait y) := by
      rw [Function.update_of_ne (ap.flags y).2.2.1 _ _, keep₄ _ (ap.flags y).2.2.1]
    have frame₅ (z : A) (hz : z ∉ L.cells l) (hwz : z ∉ body.writes) :
        Function.update s₄ L.go (s₄ L.go && !s₄ hit) z = s z := by
      rw [Function.update_of_ne (fun e => hz (by subst e; exact Level.go_mem_cells L l)) _ _, keep₄ z
        (fun e => hz (by subst e; exact Level.go_mem_cells L l)),
        keep₃ z (fun y hy => fun e => hz (by subst e; exact Level.wait_mem_cells L (hl ▸ hy))), frame₂ z hwz]
      exact keep₀ z (fun e => hz (by subst e; exact Level.seen_mem_cells L l))
        fun u hu => fun e => hz (by subst e; exact Level.cur_mem_cells L hu)
    have rest₅ (z : A) (hz : z ∉ L.rest l) :
        Function.update s₄ L.go (s₄ L.go && !s₄ hit) z = s₂ z := by
      rw [Function.update_of_ne (fun e => hz (by subst e; exact Level.go_mem_rest L l)) _ _, keep₄ z
        (fun e => hz (by subst e; exact Level.go_mem_rest L l)),
        keep₃ z (fun y hy => fun e => hz (by subst e; exact Level.wait_mem_rest L hy))]
    have R₅ : R (Function.update s₄ L.go (s₄ L.go && !s₄ hit)) :=
      hR s _ (fun z hz hwz _ => frame₅ z hz hwz) hRs
    have rpick : Runs (L.pick l) s s₁ (1 + 2 * l.length) := (run_put false L.seen s).seq r₁
    have ragain : Runs (L.again l hit) s₃ (Function.update s₄ L.go (s₄ L.go && !s₄ hit))
        (l.length + 1 + 1) := r₄.seq r₅
    have run₅ : Runs (L.step l hit body) s (Function.update s₄ L.go (s₄ L.go && !s₄ hit))
        (1 + 2 * l.length + (t₂ + (l.length + (l.length + 1 + 1)))) :=
      rpick.seq (r₂.seq (r₃.seq ragain))
    have bound : T + 5 * l.length + 5 ≤ (rest.length + 1 + 1) * (T + 5 * l.length + 5) :=
      Nat.le_mul_of_pos_left _ (by omega)
    cases hb : s₂ hit with
    | false =>
      obtain ⟨s₆, u₆, r₆, res₆, hit₆, fr₆, R₆, le₆⟩ := ih (pre ++ [x])
        (by rw [List.append_assoc, List.singleton_append]; exact hl) k hk' _
        R₅ (by rw [hit₅, hb]) (fun y hy => (wait₅ y).trans (wait₃ y hy)) (by rw [go₅, hb]; simp)
      refine ⟨s₆, _, Runs.step hg₁ run₅ r₆, ?_, hit₆,
        fun z hz hwz hhit => (fr₆ z hz hwz hhit).trans (frame₅ z hz hwz), R₆, ?_⟩
      · rcases res₆ with h | h
        · exact Or.inl h
        · refine Or.inr fun y hy => ?_
          rcases List.mem_cons.mp hy with rfl | hy'
          · rcases res with h' | q
            · rw [h'] at hb
              exact Bool.noConfusion hb
            · exact q
          · exact h y hy'
      · rw [hlen', Nat.succ_mul (rest.length + 1) (T + 5 * l.length + 5)]
        omega
    | true =>
      have hg₂ : Function.update s₄ L.go (s₄ L.go && !s₄ hit) L.go = false := by
        rw [go₅]; simp [hb]
      refine ⟨_, _, Runs.step hg₁ run₅ (Runs.exit hg₂), Or.inl (hit₅.trans hb),
        fun _ => ⟨s₂, W₂ hb, rest₅⟩, fun z hz hwz _ => frame₅ z hz hwz, R₅, ?_⟩
      rw [hlen']
      omega

/-- The level from scratch: every element pending, then one pass. The whole level
writes only its own cells, its body's writes and the hit cell. -/
theorem Level.run_sim (L : Level A α) (hit : A) (body : Cmd A) (Q : α → Prop) (T : ℕ)
    (R W : Store A → Prop) (l : List α) (ap : L.Apart hit body l)
    (hR : ∀ s s', (∀ z, z ∉ L.cells l → z ∉ body.writes → z ≠ hit → s' z = s z) → R s → R s')
    (hbody : ∀ x ∈ l, ∀ s : Store A, R s → s hit = false →
      (∀ y ∈ l, s (L.cur y) = decide (y = x)) →
      ∃ s' t, Runs body s s' t ∧ (s' hit = true ∨ Q x) ∧ (s' hit = true → W s') ∧ t ≤ T) (k : ℕ)
    (hk : l.length ≤ k) (s : Store A) (hRs : R s) (hhit : s hit = false) :
    ∃ s' u, Runs (L.run k l hit body) s s' u ∧
      (s' hit = true ∨ ∀ x ∈ l, Q x) ∧
      (s' hit = true → ∃ s₂, W s₂ ∧ ∀ z, z ∉ L.rest l → s' z = s₂ z) ∧
      (∀ z, z ∉ L.cells l → z ∉ body.writes → z ≠ hit → s' z = s z) ∧ R s' ∧
      u ≤ (l.length + 1) * (T + 5 * l.length + 5) + 2 * l.length + 3 := by
  have nd : l.Nodup := ap.nodup
  -- every element pending
  obtain ⟨s₁, r₁, val₁, keep₁⟩ := each_gates l (fun _ _ _ => true) L.wait L.wait L.wait nd
    (fun y hy z hz ne => ⟨fun e => ne (ap.wait e), fun e => ne (ap.wait e),
      fun e => ne (ap.wait e)⟩) s
  have wait₁ (y : α) (hy : y ∈ l) : s₁ (L.wait y) = true := val₁ y hy
  have fr₁ (z : A) (hz : z ∉ L.cells l) : s₁ z = s z :=
    keep₁ z fun y hy => fun e => hz (by rw [← e]; exact Level.wait_mem_cells L hy)
  -- the seen flag cleared
  obtain ⟨s₂, r₂, seen₂, keep₂⟩ := run_put_into false L.seen s₁
  have wait₂ (y : α) (hy : y ∈ l) : s₂ (L.wait y) = true :=
    (keep₂ _ (ap.flags y).1).trans (wait₁ y hy)
  have fr₂ (z : A) (hz : z ∉ L.cells l) : s₂ z = s z :=
    (keep₂ z (fun e => hz (by rw [e]; exact Level.seen_mem_cells L l))).trans (fr₁ z hz)
  have hit₂ : s₂ hit = s hit := (keep₂ hit ap.hitCells.1).trans (fr₁ hit ap.hit_not_mem)
  have R₂ : R s₂ := hR s s₂ (fun z hz _ _ => fr₂ z hz) hRs
  -- decide whether to continue
  obtain ⟨s₃, r₃, go₃, keep₃⟩ := run_orInto L.go l L.wait (fun y hy => (ap.flags y).2.2.1) s₂
  have any₃ : l.any (fun y => s₂ (L.wait y)) = decide (l ≠ []) := by
    rw [any_eq_of (fun y hy => wait₂ y hy)]
    cases l with
    | nil => simp
    | cons a t => simp
  have hit₃ : s₃ hit = s hit := (keep₃ hit ap.hitCells.2).trans hit₂
  obtain ⟨s₄, r₄, go₄, keep₄⟩ := run_gate (fun g f => g && !f) L.go hit L.go s₃
  have go₅ : s₄ L.go = decide (l ≠ []) := by
    rw [go₄, go₃, any₃, hit₃, hhit]; simp
  have hit₄ : s₄ hit = s hit := (keep₄ hit ap.hitCells.2).trans hit₃
  have wait₄ (y : α) (hy : y ∈ l) : s₄ (L.wait y) = true :=
    (keep₄ _ (ap.flags y).2.2.1).trans (keep₃ _ (ap.flags y).2.2.1) |>.trans (wait₂ y hy)
  have fr₄ (z : A) (hz : z ∉ L.cells l) : s₄ z = s z :=
    (keep₄ z (fun e => hz (by rw [e]; exact Level.go_mem_cells L l))).trans
      ((keep₃ z (fun e => hz (by rw [e]; exact Level.go_mem_cells L l))).trans (fr₂ z hz))
  have R₄ : R s₄ := hR s s₄ (fun z hz _ _ => fr₄ z hz) hRs
  -- one pass
  obtain ⟨s₅, u₅, r₆, res₆, hit₆, fr₆, R₆, le₆⟩ := Level.scan_sim L hit body Q T R W l ap hR hbody [] l rfl k hk _
    R₄ (by rw [hit₄, hhit]) (fun y hy => (wait₄ y hy).trans (decide_eq_true hy).symm) go₅
  have ragain : Runs (L.again l hit) s₂ s₄ (l.length + 1 + 1) := r₃.seq r₄
  refine ⟨s₅, _, r₁.seq (r₂.seq (ragain.seq r₆)), res₆, hit₆,
    fun z hz hwz hhit => (fr₆ z hz hwz hhit).trans (fr₄ z hz), R₆, ?_⟩
  omega

/-- A level around a body whose contract refers to the store the level starts
from. `Keep` names cells the body leaves alone, `Base` depends only on cells
outside the level, the body's writes and the hit cell, and `W` only on cells
outside the rest cells. So what the body found survives the level, `Base` and
the kept cells survive it, and the level answers with a hit or with a rejection
of each of its elements. -/
theorem Level.wrap_sim (L : Level A α) (hit : A) (body : Cmd A) (l : List α)
    (ap : L.Apart hit body l) (k : ℕ) (hk : l.length ≤ k)
    {Keep : A → Prop} (hkeep : ∀ z, Keep z → z ∉ L.cells l ∧ z ∉ body.writes ∧ z ≠ hit)
    {Base : Store A → Prop}
    (hbase : ∀ s s', (∀ z, z ∉ L.cells l → z ∉ body.writes → z ≠ hit → s' z = s z) →
      Base s → Base s')
    {Q : α → Prop} {W : Store A → Prop} {T : ℕ}
    (hW : ∀ s s', (∀ z, z ∉ L.rest l → s' z = s z) → W s → W s')
    {s : Store A} (hRs : Base s) (hhit : s hit = false)
    (hbody : ∀ x ∈ l, ∀ s₁ : Store A, Base s₁ → (∀ z, Keep z → s₁ z = s z) → s₁ hit = false →
      (∀ y ∈ l, s₁ (L.cur y) = decide (y = x)) →
      ∃ s' t, Runs body s₁ s' t ∧ (s' hit = true ∨ Q x) ∧ (s' hit = true → W s') ∧ t ≤ T) :
    ∃ s' u, Runs (L.run k l hit body) s s' u ∧
      (s' hit = true ∨ ∀ x ∈ l, Q x) ∧ (s' hit = true → W s') ∧
      (∀ z, z ∉ L.cells l → z ∉ body.writes → z ≠ hit → s' z = s z) ∧
      Base s' ∧ (∀ z, Keep z → s' z = s z) ∧
      u ≤ (l.length + 1) * (T + 5 * l.length + 5) + 2 * l.length + 3 := by
  have hR : ∀ s₁ s₂ : Store A,
      (∀ z, z ∉ L.cells l → z ∉ body.writes → z ≠ hit → s₂ z = s₁ z) →
      (Base s₁ ∧ ∀ z, Keep z → s₁ z = s z) → Base s₂ ∧ ∀ z, Keep z → s₂ z = s z := by
    intro s₁ s₂ h ⟨hb, hk'⟩
    exact ⟨hbase s₁ s₂ h hb, fun z hz =>
      (h z (hkeep z hz).1 (hkeep z hz).2.1 (hkeep z hz).2.2).trans (hk' z hz)⟩
  obtain ⟨s', u, run, res, hitW, frame, R', le⟩ :=
    Level.run_sim L hit body Q T (fun s₁ => Base s₁ ∧ ∀ z, Keep z → s₁ z = s z) W l ap hR
      (fun x hx s₁ hR₁ hh hcur => hbody x hx s₁ hR₁.1 hR₁.2 hh hcur) k hk s ⟨hRs, fun _ hz => rfl⟩
      hhit
  refine ⟨s', u, run, res, fun h => ?_, frame, R'.1, R'.2, le⟩
  obtain ⟨s₂, hW₂, hag⟩ := hitW h
  exact hW s₂ s' hag hW₂

end Simulation

section Size
omit [DecidableEq A] in
lemma Level.pick_size (L : Level A α) (l : List α) : (L.pick l).size = 4 * l.length + 3 := by
  simp only [Level.pick, Cmd.size, size_each_pair, put]
  omega

omit [DecidableEq A] in
lemma Level.retire_size (L : Level A α) (l : List α) : (L.retire l).size = 2 * l.length + 1 := by
  simp only [Level.retire, size_each_gate]

omit [DecidableEq A] in
lemma Level.again_size (L : Level A α) (l : List α) (hit : A) :
    (L.again l hit).size = 2 * l.length + 5 := by
  simp only [Level.again, Cmd.size, orInto, put, size_each_gate]
  omega

omit [DecidableEq A] in
lemma Level.step_size (L : Level A α) (l : List α) (hit : A) (body : Cmd A) :
    (L.step l hit body).size = body.size + 8 * l.length + 12 := by
  simp only [Level.step, Cmd.size, Level.pick_size, Level.retire_size, Level.again_size]
  omega

omit [DecidableEq A] in
lemma Level.scan_size (L : Level A α) (k : ℕ) (l : List α) (hit : A) (body : Cmd A) :
    (L.scan k l hit body).size = body.size + 8 * l.length + 13 := by
  simp only [Level.scan, Cmd.size, Level.step_size]

omit [DecidableEq A] in
/-- The code of a level is its body's code plus a budget linear in the list. -/
lemma Level.run_size (L : Level A α) (k : ℕ) (l : List α) (hit : A) (body : Cmd A) :
    (L.run k l hit body).size = body.size + 12 * l.length + 23 := by
  simp only [Level.run, Cmd.size, Level.again_size, Level.scan_size, size_each_gate, put]
  omega

end Size

section Uses

omit [DecidableEq A] in
lemma Level.put_uses {Q : A → Prop} (v : Bool) (c : A) (h : Q c) : (put v c).Uses Q :=
  ⟨h, h, h⟩

/-- A level mentions its own cells, the hit cell and the cells of its body. -/
lemma Level.run_uses (L : Level A α) (k : ℕ) (l : List α) (hit : A) (body : Cmd A) {Q : A → Prop}
    (hc : ∀ z ∈ L.cells l, Q z) (hh : Q hit) (hb : body.Uses Q) : (L.run k l hit body).Uses Q := by
  have hw (y : α) (hy : y ∈ l) : Q (L.wait y) := hc _ (Level.wait_mem_cells L hy)
  have hu (y : α) (hy : y ∈ l) : Q (L.cur y) := hc _ (Level.cur_mem_cells L hy)
  have hs : Q L.seen := hc _ (Level.seen_mem_cells L l)
  have hg : Q L.go := hc _ (Level.go_mem_cells L l)
  have pick : (L.pick l).Uses Q := by
    simp only [Level.pick, Cmd.Uses, uses_each]
    exact ⟨Level.put_uses false _ hs, fun y hy => ⟨⟨hw y hy, hs, hu y hy⟩, ⟨hs, hw y hy, hs⟩⟩⟩
  have retire : (L.retire l).Uses Q := by
    simp only [Level.retire, Cmd.Uses, uses_each]
    exact fun y hy => ⟨hw y hy, hu y hy, hw y hy⟩
  have again : (L.again l hit).Uses Q := by
    simp only [Level.again, Cmd.Uses, orInto, uses_each]
    exact ⟨⟨Level.put_uses false _ hg, fun y hy => ⟨hg, hw y hy, hg⟩⟩, ⟨hg, hh, hg⟩⟩
  have scan : (L.scan k l hit body).Uses Q := by
    simp only [Level.scan, Cmd.Uses]
    exact ⟨hg, pick, hb, retire, again⟩
  simp only [Level.run, Cmd.Uses, uses_each]
  exact ⟨fun y hy => Level.put_uses true _ (hw y hy), Level.put_uses false _ hs, again, scan⟩

end Uses

section Cells

/-- The cells none of which is a cell of a level are not cells of the level. -/
lemma Level.not_cells_of {L : Level A α} {l : List α} {P : A → Prop} {z : A}
    (hc : ∀ z ∈ L.cells l, ¬ P z) (hz : P z) : z ∉ L.cells l := fun h => hc z h hz

/-- The rest cells of a level are a subset of its cells. -/
lemma Level.not_rest_of {L : Level A α} {l : List α} {z : A} (h : z ∉ L.cells l) : z ∉ L.rest l :=
  fun hr => h (Level.rest_subset L l hr)

end Cells

section Time

/-- The steps of one level over `r` elements around a body of at most `t` steps. -/
def levelTime (r t : ℕ) : ℕ := (r+1) * (t + 5*r + 5) + 2*r + 3

/-- Nesting `k` levels of factor `r+1`, each adding `c` to the body's cost before
multiplying, around `t`. -/
def nest (r c : ℕ) : ℕ → ℕ → ℕ
  | 0, t => t
  | k+1, t => (r+1) * (nest r c k t + c)

/-- Nesting is monotone in the body's cost. -/
lemma nest_mono (r c : ℕ) : ∀ {k t t' : ℕ}, t ≤ t' → nest r c k t ≤ nest r c k t'
  | 0, _, _, h => h
  | k+1, t, t', h => by
      simp only [nest]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (nest_mono r c h) _)

/-- Nesting `k` levels costs the `k`-th power of the factor on the body and `k`
overheads. -/
lemma nest_le (r c : ℕ) : ∀ k t, nest r c k t ≤ (r+1)^k * (t + k*c)
  | 0, t => by simp [nest]
  | k+1, t =>
      calc nest r c (k+1) t = (r+1) * (nest r c k t + c) := rfl
        _ ≤ (r+1) * ((r+1)^k * (t + k*c) + c) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (nest_le r c k t) _)
        _ ≤ (r+1) * ((r+1)^k * (t + k*c) + (r+1)^k * c) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left
            (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))) _)
        _ = (r+1)^(k+1) * (t + (k+1)*c) := by rw [Nat.pow_succ']; ring

/-- A level costs its factor on the body and one overhead of `7r+8` inside the factor. -/
lemma levelTime_nest (r t : ℕ) : levelTime r t ≤ nest r (7*r+8) 1 t := by
  have e : (r+1) * (t + (7*r+8)) = (r+1) * (t + 5*r + 5) + (r+1) * (2*r+3) := by ring
  have h : 2*r + 3 ≤ (r+1) * (2*r+3) := Nat.le_mul_of_pos_left _ (by omega)
  simp only [nest]
  unfold levelTime
  omega

/-- A level costs its factor on the body and one overhead of `7r+8`. -/
lemma levelTime_le (r t : ℕ) : levelTime r t ≤ (r+1) * (t + (7*r+8)) := by
  have h := levelTime_nest r t
  simp only [nest] at h
  exact h

end Time

section Decide

/-- A proposition decided by any instance is decided to true. The instance is an
ordinary argument, so it is read from the bits compared, never synthesized. -/
lemma bits_true {p : Prop} {inst : Decidable p} (h : p) : @decide p inst = true := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- A proposition decided to true by any instance holds. -/
lemma bits_of_true {p : Prop} {inst : Decidable p} (h : @decide p inst = true) : p := by
  cases inst with
  | isTrue hp => exact hp
  | isFalse _ => exact Bool.noConfusion h

/-- Two equivalent propositions decide to the same bit, whichever instances decide them. -/
lemma decide_iff {p q : Prop} {ip : Decidable p} {iq : Decidable q} (h : p ↔ q) :
    (@decide p ip : Bool) = @decide q iq :=
  Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, decide_eq_true_iff]; exact h)

/-- A decided proposition follows from a decided equality of bits. -/
lemma decide_of_eq {p q : Prop} {ip : Decidable p} {iq : Decidable q} (h : @decide p ip = @decide q iq)
    (hp : p) : q := bits_of_true (h ▸ bits_true hp)

end Decide

end ATSPCore.Cells

import MathProofs.Kirkman27.Incidence

namespace Kirkman27

theorem hit_and {a b i : Nat} : Hit (a &&& b) i ↔ Hit a i ∧ Hit b i := by simp [Hit]

theorem hit_or {a b i : Nat} : Hit (a ||| b) i ↔ Hit a i ∨ Hit b i := by simp [Hit]

theorem hit_gather {f : Nat → Nat} {n i : Nat} :
    Hit (gather f n) i ↔ ∃ j, j < n ∧ Hit (f j) i := by
  induction n with
  | zero => simp [Hit,gather]
  | succ n ih =>
    rw [gather, hit_or, ih]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|e
      · exact .inr h
      · exact .inl ⟨j,e,h⟩

def imageBits (n : Nat) (f : Nat → Nat) (s : Nat) :=
  gather (fun i => if s.testBit i then one (f i) else 0) n

theorem hit_image {n i s : Nat} {f : Nat → Nat} :
    Hit (imageBits n f s) i ↔ ∃ j, j < n ∧ Hit s j ∧ f j = i := by
  rw [imageBits, hit_gather]
  apply exists_congr
  intro j
  by_cases e : s.testBit j = true
  · simp only [e, ite_true, hit_one]
    simp [Hit, e]
  · simp [e,Hit]

namespace Cyclic

/-- Columns are blocks, rows are parallel classes. The second table permits
exactly the classes meeting a given row at most once. -/
structure Grid where
  p : Board
  ok : Nat → Nat

def collisions (row : Nat) (col : Nat → Nat) :=
  gather (fun a =>
    let x := field 7 row a
    col x &&& incidence a row col) 9

def Index.grid (t : Index) : Grid :=
  let p := matrix t.n 9 117 t.row
  ⟨p, fetch fun i => erase p.live (collisions (t.row i) p.col)⟩

/-- A relaxation of an orthogonal resolution. The second family u is
nonempty. Its classes meet each row of s at most once. On any row they
touch, their union must contain every block. We even drop disjointness
within u, and do not prescribe which or how many rows are touched. -/
structure Line (g : Grid) (s u : Nat) : Prop where
  base : Cover g.p s
  someClass : ∃ j, Hit u j
  valid : ∀ j, Hit u j → Hit g.p.live j
  cross : ∀ i, Hit s i → ∀ j, Hit u j → Hit (g.ok i) j
  uniform : ∀ i, Hit s i → ∀ j, Hit u j → Hit (g.p.clash i) j →
    ∀ k, Hit u k → Hit (g.p.clash i) k
  fill : ∀ i, Hit s i → ∀ j, Hit u j → Hit (g.p.clash i) j →
    ∀ x, x < g.p.width → Hit (g.p.col x) i → ∃ k, Hit u k ∧ Hit (g.p.col x) k

/-- One missing block rules out *all* transversals touching its row.
When needed, split on whether a particular row is touched. -/
def kill (g : Grid) (s : Nat) : Nat → Nat → Nat → Bool
  | 0, a, _ => a == 0
  | n+1, a, z =>
    a == 0 ||
    (let i := (z >>> 8) % 2048
     let x := z % 128
     let b := g.p.clash i
     let w := z >>> 19
     (s &&& one i != 0) && kill g s n (erase a b) w &&
       (if x == 127 then kill g s n (a &&& b) (w >>> 256)
        else x < g.p.width && (g.p.col x &&& one i != 0) && (a &&& g.p.col x == 0)))

theorem from_one {a i : Nat} (h : a &&& one i ≠ 0) : Hit a i := by
  apply Classical.byContradiction
  intro e
  apply h
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  change Hit (_ &&& _) j ↔ Hit 0 j
  rw [hit_and, hit_one]
  simp [Hit] at e ⊢
  rintro _ rfl
  simp_all

theorem kill_sound {g : Grid} {s u a z n : Nat} (h : Line g s u)
    (live : ∀ j, Hit u j → Hit a j) (e : kill g s n a z = true) : False := by
  induction n generalizing a z with
  | zero =>
    obtain ⟨j,hj⟩ := h.someClass
    simp only [kill, beq_iff_eq] at e
    simpa [Hit,e] using live j hj
  | succ n ih =>
    simp only [kill, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at e
    rcases e with e|⟨⟨si,hn⟩,hx⟩
    · obtain ⟨j,hj⟩ := h.someClass
      simpa [Hit,e] using live j hj
    have hi := from_one si
    apply ih _ hn
    intro j hj
    apply keep (live j hj)
    intro hit
    split at hx
    · apply ih _ hx
      intro k hk
      apply hit_and.mpr
      refine ⟨live k hk, ?_⟩
      -- A touched row has to meet every transversal of the same line.
      exact h.uniform _ hi j hj hit k hk
    · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hx
      obtain ⟨k,hk,hy⟩ := h.fill _ hi j hj hit _ hx.1.1 (from_one hx.1.2)
      exact misses hx.2 (live k hk) hy

end Cyclic
end Kirkman27

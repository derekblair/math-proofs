import Init

/-!
An exact-cover refutation calculus. Natural numbers represent finite sets by
their characteristic bits. Columns are sets of row indices. The conflict
relation may include secondary columns (constraints used only for packing).

Each internal node names an unoccupied mandatory column. A branch record
gives a row and a length in bits. These lengths merely locate subtraces.
Even overlapping records are safe: the last sibling must leave no candidate
bit unexamined. A terminal can invoke the application-specific test only if
there are no live rows left. No assumption about the number of rows in a
solution is needed.
-/

namespace Kirkman27

abbrev Hit (s i : Nat) := s.testBit i = true

def one (i : Nat) := 1 <<< i

@[simp] theorem hit_one {i j : Nat} : Hit (one i) j ↔ i = j := by
  simp [Hit, one, Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem misses {a b i : Nat} (e : a &&& b = 0) (h : Hit a i) : ¬ Hit b i := by
  intro g
  have t := congrArg (fun n : Nat => n.testBit i) e
  simp [show a.testBit i = true from h, show b.testBit i = true from g] at t

def erase (a b : Nat) := a ^^^ (a &&& b)

theorem keep {a b i : Nat} (h : Hit a i) (g : ¬ Hit b i) : Hit (erase a b) i := by
  unfold Hit at *
  simp [erase, h, g]

structure Board where
  width : Nat
  col : Nat → Nat
  clash : Nat → Nat
  live : Nat

/-- Mandatory columns have witnesses and distinct rows must be compatible. -/
structure Cover (p : Board) (s : Nat) : Prop where
  valid : ∀ i, Hit s i → Hit p.live i
  total : ∀ x, x < p.width → ∃ i, Hit s i ∧ Hit (p.col x) i
  apart : ∀ i, Hit s i → ∀ j, Hit s j → i ≠ j → ¬ Hit (p.clash i) j

/-- Accumulating intersections allows inexpensive extra tests at a leaf. -/
def branches (f : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, m => m == 0
  | n+1, z, m =>
    m == 0 ||
      (let i := z % 2048
       let k := (z >>> 11) % 16777216
       f i ((z >>> 35) % (one k)) &&
       branches f n (z >>> (35+k)) (erase m (one i)))

theorem branches_sound {f : Nat → Nat → Bool} {n z m : Nat}
    (h : branches f n z m = true) (i : Nat) (hi : Hit m i) :
    ∃ w, f i w = true := by
  induction n generalizing z m with
  | zero =>
    simp only [branches, beq_iff_eq] at h
    simp [Hit, h] at hi
  | succ n ih =>
    simp only [branches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨hf, hr⟩
    · simp [Hit, h] at hi
    by_cases e : z % 2048 = i
    · subst i
      exact ⟨_, hf⟩
    exact ih hr (keep hi (mt hit_one.mp e))

def walk (p : Board) (filter : Nat → Nat) (accept : Nat → Nat → Nat → Bool) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, z, a, b, c => a == 0 && accept b c z
  | n+1, z, a, b, c =>
    let x := z % 128
    x < p.width && b &&& p.col x == 0 &&
      branches (fun i w => walk p filter accept n w
        (erase a (p.clash i)) (b ||| one i) (c &&& filter i))
        2048 (z >>> 7) (a &&& p.col x)

structure State (s pool : Nat) (filter : Nat → Nat) (a b c : Nat) : Prop where
  part : ∀ i, Hit b i → Hit s i
  rest : ∀ i, Hit s i → Hit b i ∨ Hit a i
  pass : ∀ j, Hit pool j → (∀ i, Hit b i → Hit (filter i) j) → Hit c j

theorem State.next {p : Board} {s pool a b c i : Nat} {filter : Nat → Nat}
    (t : State s pool filter a b c) (hs : Cover p s) (hi : Hit s i) :
    State s pool filter (erase a (p.clash i)) (b ||| one i) (c &&& filter i) := by
  have add (j : Nat) : Hit (b ||| one i) j ↔ Hit b j ∨ i = j := by
    rw [← hit_one]
    simp [Hit]
  constructor
  · intro j hj
    rcases (add j).mp hj with hb | rfl
    · exact t.part j hb
    · exact hi
  · intro j hj
    rw [add]
    by_cases e : i = j
    · exact .inl (.inr e)
    rcases t.rest j hj with h | h
    · exact .inl (.inl h)
    · exact .inr (keep h (hs.apart i hi j hj e))
  · intro j hj h
    exact (Nat.testBit_and ..).trans (Bool.and_eq_true_iff.mpr
      ⟨t.pass j hj fun k hk => h k ((add k).mpr (.inl hk)), h i ((add i).mpr (.inr rfl))⟩)

theorem walk_sound {p : Board} {s pool n z a b c : Nat} {filter : Nat → Nat}
    {accept : Nat → Nat → Nat → Bool} (hs : Cover p s) (t : State s pool filter a b c)
    (h : walk p filter accept n z a b c = true) :
    ∃ c' z', (∀ j, Hit pool j → (∀ i, Hit s i → Hit (filter i) j) → Hit c' j) ∧ accept s c' z' = true := by
  induction n generalizing z a b c with
  | zero =>
    simp only [walk, Bool.and_eq_true, beq_iff_eq] at h
    have eq : b = s := by
      apply Nat.eq_of_testBit_eq
      intro i
      apply Bool.eq_iff_iff.mpr
      refine ⟨t.part i, fun hi => (t.rest i hi).resolve_right ?_⟩
      simp [Hit, h.1]
    subst b
    exact ⟨c,z,t.pass,h.2⟩
  | succ n ih =>
    simp only [walk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨i,hi,hx⟩ := hs.total _ h.1.1
    have ha := (t.rest i hi).resolve_left fun hb => misses h.1.2 hb hx
    obtain ⟨w,hw⟩ := branches_sound h.2 i
      ((Nat.testBit_and ..).trans (Bool.and_eq_true_iff.mpr ⟨ha,hx⟩))
    exact ih (t.next hs hi) hw

theorem initial {p : Board} {s : Nat} (hs : Cover p s)
    (pool : Nat) (filter : Nat → Nat) : State s pool filter p.live 0 pool := by
  constructor
  · simp [Hit]
  · exact fun i h => .inr (hs.valid i h)
  · exact fun _ h _ => h

def check (p : Board) (accept : Nat → Nat → Bool) (n z : Nat) :=
  walk p (fun _ => 0) (fun b _ w => accept b w) n z p.live 0 0

theorem checked {p : Board} {s n z : Nat} {accept : Nat → Nat → Bool}
    (hs : Cover p s) (h : check p accept n z = true) : ∃ w, accept s w = true := by
  obtain ⟨_,w,_,g⟩ := walk_sound hs (initial hs 0 (fun _ => 0))
    (accept := fun b _ w => accept b w) h
  exact ⟨w,g⟩

end Kirkman27

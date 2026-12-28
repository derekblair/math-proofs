import HasseAffineLog

/-! A row starts and ends at the same control label. It may visit
many different labels, each charged its own positive multiplicity.
Check that executing row i gives precisely the input for row i+1. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K] {P : Program K L}

def mapFile (g : Span → Span) (s : File K) : File K :=
  s.map fun p => (p.1,p.2.map fun x => (x.1,g x.2))

private theorem map_memory (g : Span → Span) (i j : ℕ) (eq : ∀ a, (g a).size i = a.size j)
    (s : File K) : memory (mapFile g s) i = memory s j := by
  have tape (t : Tape) :
      bitsAt i (t.map fun x => (x.1,g x.2)) = bitsAt j t := by
    induction t with
    | nil => rfl
    | cons x t ih =>
      obtain ⟨b,a⟩ := x
      simp only [List.map_cons, bitsAt, eq, ih]
  funext k
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨u,t⟩ := p
    by_cases h : k = u
    · simp only [memory, mapFile, List.map_cons, read, h, ite_true, tape]
    · simp only [memory, mapFile, List.map_cons, read, h, ite_false] at ih ⊢
      exact ih

theorem shift (s : File K) (i : ℕ) :
    memory (mapFile Span.next s) i = memory s (i+1) :=
  map_memory _ _ _ (fun a => Span.next_size a i) s

theorem specialize (s : File K) (i : ℕ) :
    memory (mapFile (Span.fixAt i) s) 0 = memory s i :=
  map_memory _ _ _ (fun a => Span.fix_size a i) s

abbrev Turn (K : Type) := File K × Row

def loop (P : Program K L) (eq : MatchPC L) (m : ℕ) (start : L) :
    ℕ → L → File K → Option (Turn K)
  | 0, _, _ => none
  | fuel+1, l, s =>
    match band P eq m l s with
    | some (some j,t,b) =>
      if eq.same j start then some (t,[b])
      else (loop P eq m start fuel j t).map fun v => (v.1,b :: v.2)
    | _ => none

theorem loop_ok {eq : MatchPC L} {m : ℕ} {start l : L} {v : File K} {r : Turn K}
    {fuel : ℕ} (ok : loop P eq m start fuel l v = some r) (i : ℕ) (le : i ≤ m) :
    Follows P (some l) (memory v i) (some start) (memory r.1 i) (expand i r.2) := by
  induction fuel generalizing l v r with
  | zero => contradiction
  | succ fuel ih =>
    rw [loop] at ok
    cases h : band P eq m l v with
    | none => rw [h] at ok; contradiction
    | some p =>
      obtain ⟨pc,t,b⟩ := p
      cases pc with
      | none => rw [h] at ok; contradiction
      | some j =>
        have first := band_ok h i le
        rw [h] at ok
        simp only at ok
        split at ok
        · rename_i hit
          cases ok
          have same := eq.sound hit
          subst j
          simpa only [expand,List.flatMap_cons,List.flatMap_nil,List.append_nil] using first
        · obtain ⟨u,pass,rfl⟩ := Option.map_eq_some_iff.mp ok
          exact first.append (ih pass)

structure Tile where
  runs : Row
  count : ℕ

def Tile.expand (t : Tile) : List ℕ :=
  (List.range t.count).flatMap fun i => Batch.expand i t.runs

/-- The endpoint test compares all stacks, including those not named
by the loop counter and the scratch stacks of any inner call. -/
def check (P : Program K L) (eq : MatchPC L) (fuel m : ℕ) (l : L)
    (v line : File K) : Option (File K × Tile) :=
  if mapFile (Span.fixAt 0) line = v then
    match loop P eq m l fuel l line with
    | some (t,r) =>
      if t = mapFile Span.next line then some (mapFile (Span.fixAt (m+1)) line,⟨r,m+1⟩)
      else none
    | none => none
  else none

theorem check_ok {eq : MatchPC L} {fuel m : ℕ} {l : L} {v line : File K} {r : File K × Tile}
    (ok : check P eq fuel m l v line = some r) :
    Follows P (some l) (memory v 0) (some l) (memory r.1 0) r.2.expand := by
  unfold check at ok
  split at ok
  · rename_i seed
    cases h : loop P eq m l fuel l line with
    | none => rw [h] at ok; contradiction
    | some pair =>
      obtain ⟨t,bs⟩ := pair
      rw [h] at ok
      simp only at ok
      split at ok
      · rename_i slope
        cases ok
        have row (i : ℕ) (le : i ≤ m) :
            Follows P (some l) (memory line i) (some l) (memory line (i+1)) (expand i bs) := by
          rw [← shift, ← slope]
          exact loop_ok h i le
        have all (n : ℕ) (hn : n ≤ m+1) :
            Follows P (some l) (memory line 0) (some l) (memory line n)
              ((List.range n).flatMap fun i => expand i bs) := by
          induction n with
          | zero => exact .nil
          | succ n ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            exact (ih (by omega)).append (row n (by omega))
        subst v
        simp only [specialize]
        exact all _ le_rfl
      · contradiction
  · contradiction

end HasseCounting.Stack.Replay.Batch

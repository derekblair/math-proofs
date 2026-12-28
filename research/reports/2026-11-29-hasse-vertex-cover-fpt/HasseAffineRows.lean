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

private def collect (P : Program K L) (eq : MatchPC L) (m : ℕ) (start : L) :
    ℕ → L → File K → Row → Option (Turn K)
  | 0, _, _, _ => none
  | fuel+1, l, s, acc =>
    match band P eq m l s with
    | some (some j,t,b) =>
      if eq.same j start then some (t,(b :: acc).reverse)
      else collect P eq m start fuel j t (b :: acc)
    | _ => none

private theorem collect_ok {eq : MatchPC L} {m : ℕ} {start l : L} {v : File K} {r : Turn K}
    {fuel : ℕ} {acc : Row} (ok : collect P eq m start fuel l v acc = some r) (i : ℕ) (le : i ≤ m) :
    ∃ bs, r.2 = acc.reverse ++ bs ∧
      Follows P (some l) (memory v i) (some start) (memory r.1 i) (expand i bs) := by
  induction fuel generalizing l v acc with
  | zero => contradiction
  | succ fuel ih =>
    rw [collect] at ok
    cases h : band P eq m l v with
    | none => rw [h] at ok; contradiction
    | some p =>
      obtain ⟨pc,t,b⟩ := p
      cases pc with
      | none => rw [h] at ok; contradiction
      | some j =>
        have first := band_ok h i le
        rw [h] at ok
        dsimp only at ok
        split at ok
        · rename_i hit
          cases ok
          have same := eq.sound hit
          subst j
          refine ⟨[b],by simp only [List.reverse_cons],?_⟩
          simpa only [expand,List.flatMap_cons,List.flatMap_nil,List.append_nil] using first
        · obtain ⟨bs,words,path⟩ := @ih _ _ _ ok
          refine ⟨b :: bs,?_,first.append path⟩
          rw [words,List.reverse_cons,List.append_assoc,List.singleton_append]

def loop (P : Program K L) (eq : MatchPC L) (m : ℕ) (start : L)
    (fuel : ℕ) (l : L) (v : File K) : Option (Turn K) :=
  collect P eq m start fuel l v []

/-- A counter transfer, two self loops and their two exit tests.
The guide's fuel counts bands, even when a loop moves a single bit. -/
theorem loop_five {eq : MatchPC L} {m : ℕ} {l j k : L}
    {v a b c d w : File K} {u r s t z : Band}
    (left : j ≠ l) (right : k ≠ l) (same : eq.same l l = true)
    (one : band P eq m l v = some (some j,a,u))
    (two : band P eq m j a = some (some j,b,r))
    (three : band P eq m j b = some (some k,c,s))
    (four : band P eq m k c = some (some k,d,t))
    (five : band P eq m k d = some (some l,w,z)) :
    loop P eq m l 5 l v = some (w,[u,r,s,t,z]) := by
  have hj : ¬ eq.same j l = true := fun h => left (eq.sound h)
  have hk : ¬ eq.same k l = true := fun h => right (eq.sound h)
  simp only [loop,collect,one,two,three,four,five,hj,hk,same,ite_false,ite_true] <;> rfl

theorem loop_ok {eq : MatchPC L} {m : ℕ} {start l : L} {v : File K} {r : Turn K}
    {fuel : ℕ} (ok : loop P eq m start fuel l v = some r) (i : ℕ) (le : i ≤ m) :
    Follows P (some l) (memory v i) (some start) (memory r.1 i) (expand i r.2) := by
  unfold loop at ok
  obtain ⟨bs,same,path⟩ := collect_ok ok i le
  rw [same]
  exact path

/-- Replay a successful loop with any consumer accepting each produced
band. The consumer receives the bands in chronological order. -/
theorem loop_fold {eq : MatchPC L} {m : ℕ} {start l : L} {v : File K}
    {r : Turn K} {fuel : ℕ}
    (step : Option (Option L × File K) → Band → Option (Option L × File K))
    (agree : ∀ {j s y}, band P eq m j s = some y →
      step (some (some j,s)) y.2.2 = some (y.1,y.2.1))
    (ok : loop P eq m start fuel l v = some r) :
    r.2.foldl step (some (some l,v)) = some (some start,r.1) ∧
      eq.same start start = true := by
  suffices aux : ∀ (n : ℕ) (j : L) (s : File K) (acc : Row),
      collect P eq m start n j s acc = some r →
      ∃ bs, r.2 = acc.reverse ++ bs ∧
        bs.foldl step (some (some j,s)) = some (some start,r.1) ∧
        eq.same start start = true by
    obtain ⟨bs,same,out⟩ := aux fuel l v [] ok
    rw [same]
    exact out
  intro n
  induction n with
  | zero => intros; contradiction
  | succ n ih =>
    intro j s acc h
    rw [collect] at h
    cases a : band P eq m j s with
    | none => rw [a] at h; contradiction
    | some p =>
      obtain ⟨pc,t,b⟩ := p
      cases pc with
      | none => rw [a] at h; contradiction
      | some k =>
        have first : step (some (some j,s)) b = some (some k,t) := agree a
        rw [a] at h
        dsimp only at h
        split at h
        · rename_i hit
          cases h
          have same := eq.sound hit
          subst k
          exact ⟨[b],by simp only [List.reverse_cons],first,hit⟩
        · obtain ⟨bs,words,rest,hit⟩ := ih k t (b :: acc) h
          refine ⟨b :: bs,?_,?_,hit⟩
          · rw [words,List.reverse_cons,List.append_assoc,List.singleton_append]
          · rw [List.foldl_cons,first,rest]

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
      dsimp only at ok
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

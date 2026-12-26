import MathProofs.HasseJump.Selection

/-!
# The preorder dynamic programme: states, tables, recurrence

The programme runs over a *schedule*: a list of pairs `(v, a)`, one per vertex, where `a` lists
the ancestors of `v` (its bag is `a ++ [v]`), children before parents. At a vertex `v` with
ancestors `a`, its *bag* is `B = a ++ [v]` of `b` positions.

A *state* on the bag is a total preorder of the positions, coded by `g : List ℕ` (`g p` counts
the positions weakly below `p`: the code is *self-consistent*), together with one selected
incoming and one selected outgoing bit per position. A *table* is a list of states with values.
For every state of the universe `allStates b`, `join` sums the compatible entries of two tables
(equal codes, disjoint slots), `arcStep` introduces the arc from position `pa` to `pb`
(unselected: the code of `pa` is below the code of `pb`; selected: equal codes and free slots),
`init` starts with the empty selection on every state, and `forgetTab` restricts a child's table
to the parent's bag. `nodeTab` is the recurrence at a vertex; `run` folds it over the schedule
and sums the maxima at the roots.
-/

namespace HasseJump

open Finset

section Program

variable {V : Type*} [DecidableEq V]

/-- A state of the programme on a bag: the code of a total preorder of the positions, and the
selected incoming and outgoing bits. -/
structure State where
  /-- `g p` counts the positions weakly below `p` in the preorder. -/
  g : List ℕ
  /-- The selected incoming bit of each position. -/
  ib : List Bool
  /-- The selected outgoing bit of each position. -/
  ob : List Bool
  deriving DecidableEq

/-- A table: states with values. -/
abbrev Table := List (State × ℕ)

/-- A schedule: for every vertex, its list of ancestors. -/
abbrev Schedule (V : Type*) := List (V × List V)

/-! ### Enumeration -/

/-- All lists of length `k` with entries below `b`. -/
def vecs : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | b, k + 1 => (List.range b).flatMap fun i => (vecs b k).map fun l => i :: l

theorem mem_vecs : ∀ (b k : ℕ) (l : List ℕ), l ∈ vecs b k ↔ l.length = k ∧ ∀ x ∈ l, x < b := by
  intro b k
  induction k with
  | zero =>
    intro l
    simp only [vecs, List.mem_singleton]
    constructor
    · intro h
      exact ⟨by rw [h]; rfl, fun x hx => absurd (h ▸ hx) (List.not_mem_nil (a := x))⟩
    · rintro ⟨h, _⟩
      exact List.eq_nil_of_length_eq_zero h
  | succ k ih =>
    intro l
    simp only [vecs, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, l', hl', he⟩
      obtain ⟨h1, h2⟩ := (ih l').1 hl'
      cases he
      refine ⟨by simp only [List.length_cons, h1], fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hi
      · exact h2 x hx
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h1
      | cons x l =>
        exact ⟨x, h2 x List.mem_cons_self, l,
          (ih l).2 ⟨by simpa using h1, fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩, rfl⟩

theorem sum_map_const (l : List ℕ) (c : ℕ) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

theorem length_vecs (b k : ℕ) : (vecs b k).length = b ^ k := by
  induction k with
  | zero => simp [vecs]
  | succ k ih =>
    rw [vecs, List.length_flatMap]
    simp only [List.length_map, ih]
    rw [sum_map_const, List.length_range, pow_succ']

/-- All Boolean lists of length `b`. -/
def bitVecs (b : ℕ) : List (List Bool) := (vecs 2 b).map fun l => l.map fun n => n == 1

theorem mem_bitVecs (b : ℕ) (l : List Bool) : l ∈ bitVecs b ↔ l.length = b := by
  simp only [bitVecs, List.mem_map]
  constructor
  · rintro ⟨l', hl', rfl⟩
    rw [List.length_map, (mem_vecs 2 b l' |>.1 hl').1]
  · intro h
    refine ⟨l.map fun x => if x then 1 else 0, ?_, ?_⟩
    · refine (mem_vecs 2 b _).2 ⟨by rw [List.length_map]; exact h, ?_⟩
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      cases y <;> simp
    · rw [List.map_map]
      simpa using List.map_congr_left (f := (fun n => n == 1) ∘ fun x => if x then 1 else 0) (g := id)
        (fun x _ => by cases x <;> rfl)

/-! ### Codes of preorders -/

/-- The number of positions `q < b` whose code is weakly below the code of `p`. -/
def cnt (g : List ℕ) (b p : ℕ) : ℕ :=
  ((List.range b).filter fun q => g.getD q 0 ≤ g.getD p 0).length

/-- A code of a total preorder on `b` positions: it counts itself. -/
def selfCons (b : ℕ) (g : List ℕ) : Bool :=
  (List.range b).all fun p => decide (g.getD p 0 = cnt g b p)

/-- All codes on `b` positions. -/
def allCodes (b : ℕ) : List (List ℕ) := (vecs (b + 1) b).filter (selfCons b)

theorem mem_allCodes (b : ℕ) (g : List ℕ) : g ∈ allCodes b ↔ g ∈ vecs (b + 1) b ∧ selfCons b g = true :=
  List.mem_filter

/-- All states on `b` positions. -/
def allStates (b : ℕ) : List State :=
  (allCodes b).flatMap fun g => (bitVecs b).flatMap fun ib => (bitVecs b).map fun ob => ⟨g, ib, ob⟩

theorem mem_allStates (b : ℕ) (s : State) :
    s ∈ allStates b ↔ s.g ∈ allCodes b ∧ s.ib ∈ bitVecs b ∧ s.ob ∈ bitVecs b := by
  simp only [allStates, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨g, hg, ib, hib, ob, hob, rfl⟩
    exact ⟨hg, hib, hob⟩
  · rintro ⟨hg, hib, hob⟩
    exact ⟨_, hg, _, hib, _, hob, rfl⟩

/-! ### Lists of numbers -/

/-- The maximum of a list of numbers; zero for the empty list. -/
def maxList (l : List ℕ) : ℕ := l.foldl max 0

theorem foldl_max (a : ℕ) (l : List ℕ) : List.foldl max a l = max a (List.foldl max 0 l) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (max a x), ih (max 0 x), Nat.zero_max, Nat.max_assoc]

theorem maxList_cons (x : ℕ) (l : List ℕ) : maxList (x :: l) = max x (maxList l) :=
  foldl_max x l

theorem le_maxList_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ maxList l := by
  induction l with
  | nil => exact absurd h (List.not_mem_nil (a := a))
  | cons x l ih =>
    rw [maxList_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact le_trans (ih h) (Nat.le_max_right _ _)

theorem maxList_le {l : List ℕ} {k : ℕ} (h : ∀ a ∈ l, a ≤ k) : maxList l ≤ k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [maxList_cons]
    exact Nat.max_le.2 (⟨h x List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)⟩)

theorem maxList_mem {l : List ℕ} (h : l ≠ []) : maxList l ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons x l ih =>
    rw [maxList_cons]
    by_cases hmax : maxList l ≤ x
    · have e : max x (maxList l) = x := Nat.max_eq_left hmax
      rw [e]
      exact List.mem_cons_self
    · have h1 : x < maxList l := Nat.lt_of_not_ge hmax
      have e : max x (maxList l) = maxList l := Nat.max_eq_right (le_of_lt h1)
      rw [e]
      refine List.mem_cons_of_mem _ (ih ?_)
      intro hl
      subst hl
      exact absurd h1 (Nat.not_lt_zero x)

/-! ### Equalities by positions -/

/-- The positions `0, …, n`: `0`, then the positions of `range n` shifted by one. -/
theorem range_succ_cons (n : ℕ) : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ (n := n + 1), List.range_succ (n := n), List.map_append, List.map_singleton,
      ← List.range_succ (n := n), ih, List.cons_append]

theorem all_range_succ {P : ℕ → Bool} {n : ℕ} :
    ((List.range (n + 1)).all P) = (P 0 && (List.range n).all fun k => P (k + 1)) := by
  rw [range_succ_cons, List.all_cons, List.all_map]
  rfl

/-- Equal lists of numbers, compared position by position. -/
def eqN (l l' : List ℕ) : Bool :=
  decide (l.length = l'.length) && (List.range l.length).all fun k => decide (l.getD k 0 = l'.getD k 0)

/-- Equal lists of Booleans, compared position by position. -/
def eqB (l l' : List Bool) : Bool :=
  decide (l.length = l'.length) && (List.range l.length).all fun k => decide (l.getD k false = l'.getD k false)

theorem eqN_nil (l : List ℕ) : eqN [] l = decide (l = []) := by
  cases l with
  | nil => rfl
  | cons x l => simp [eqN]

theorem eqB_nil (l : List Bool) : eqB [] l = decide (l = []) := by
  cases l with
  | nil => rfl
  | cons x l => simp [eqB]

theorem eqN_cons (x y : ℕ) (l l' : List ℕ) :
    eqN (x :: l) (y :: l') = (decide (x = y) && eqN l l') := by
  have h1 : decide ((x :: l).length = (y :: l').length) = decide (l.length = l'.length) := by
    simp only [List.length_cons, decide_eq_decide]
    exact Nat.add_left_inj
  have h2 : ((List.range (x :: l).length).all fun k => decide ((x :: l).getD k 0 = (y :: l').getD k 0))
      = (decide (x = y) && (List.range l.length).all fun k => decide (l.getD k 0 = l'.getD k 0)) := by
    rw [List.length_cons, all_range_succ]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
  unfold eqN
  rw [h1, h2, Bool.and_left_comm]

theorem eqB_cons (x y : Bool) (l l' : List Bool) :
    eqB (x :: l) (y :: l') = (decide (x = y) && eqB l l') := by
  have h1 : decide ((x :: l).length = (y :: l').length) = decide (l.length = l'.length) := by
    simp only [List.length_cons, decide_eq_decide]
    exact Nat.add_left_inj
  have h2 : ((List.range (x :: l).length).all fun k => decide ((x :: l).getD k false = (y :: l').getD k false))
      = (decide (x = y) && (List.range l.length).all fun k => decide (l.getD k false = l'.getD k false)) := by
    rw [List.length_cons, all_range_succ]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
  unfold eqB
  rw [h1, h2, Bool.and_left_comm]

theorem eqN_iff (l l' : List ℕ) : eqN l l' = true ↔ l = l' := by
  induction l generalizing l' with
  | nil =>
    rw [eqN_nil]
    simp
  | cons x l ih =>
    cases l' with
    | nil => simp [eqN]
    | cons y l' =>
      rw [eqN_cons]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hxy, h⟩
        rw [hxy]
        exact congrArg (y :: ·) h
      · intro h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨rfl, rfl⟩

theorem eqB_iff (l l' : List Bool) : eqB l l' = true ↔ l = l' := by
  induction l generalizing l' with
  | nil =>
    rw [eqB_nil]
    simp
  | cons x l ih =>
    cases l' with
    | nil => simp [eqB]
    | cons y l' =>
      rw [eqB_cons]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hxy, h⟩
        rw [hxy]
        exact congrArg (y :: ·) h
      · intro h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨rfl, rfl⟩

/-- Equal states, compared component by component. -/
def stateEq (s s' : State) : Bool := eqN s.g s'.g && eqB s.ib s'.ib && eqB s.ob s'.ob

theorem stateEq_iff (s s' : State) : stateEq s s' = true ↔ s = s' := by
  obtain ⟨g1, i1, o1⟩ := s
  obtain ⟨g2, i2, o2⟩ := s'
  simp only [stateEq, Bool.and_eq_true, eqN_iff, eqB_iff, State.mk.injEq]
  tauto

/-! ### The operations on tables -/

def takeB (n : ℕ) (l : List Bool) : List Bool := (List.range n).map fun k => l.getD k false

/-- Restrict a state on `b + 1` positions to the first `b`: the code is recomputed on them. -/
def forget (s : State) : State :=
  let b := s.g.length - 1
  ⟨(List.range b).map fun p => cnt s.g b p, takeB b s.ib, takeB b s.ob⟩

/-- Restrict every entry of a table to the first positions. -/
def forgetTab (T : Table) : Table := T.map fun e => (forget e.1, e.2)

def clearBit (l : List Bool) (k : ℕ) : List Bool :=
  (List.range l.length).map fun j => if j = k then false else l.getD j false

def zipOr (l l' : List Bool) : List Bool :=
  (List.range l.length).map fun k => l.getD k false || l'.getD k false

/-- Two states are compatible: the same code, and no position uses a slot twice. -/
def compat (s s' : State) : Bool :=
  eqN s.g s'.g && (List.range s.ib.length).all fun k =>
    !(s.ib.getD k false && s'.ib.getD k false) && !(s.ob.getD k false && s'.ob.getD k false)

/-- The union of two compatible states. -/
def merge (s s' : State) : State := ⟨s.g, zipOr s.ib s'.ib, zipOr s.ob s'.ob⟩

/-- The empty selection on every state without selected bits. -/
def init (U : List State) : Table :=
  (U.filter fun s => s.ib.all not && s.ob.all not).map fun s => (s, 0)

/-- For every state of the universe, the best sum of a compatible pair of entries. -/
def join (U : List State) (T T' : Table) : Table :=
  U.flatMap fun s =>
    let l := T.flatMap fun e =>
      (T'.filter fun e' => compat e.1 e'.1 && stateEq (merge e.1 e'.1) s).map fun e' => e.2 + e'.2
    bif 0 < l.length then [(s, maxList l)] else []

/-- Introduce the arc from position `pa` to position `pb`. Unselected: the code of `pa` is
below the code of `pb`. Selected: equal codes, and the slots of `pa` (outgoing) and `pb`
(incoming) are the selected ones of the result. -/
def weightedArcStep (wt : ℕ) (U : List State) (pa pb : ℕ) (T : Table) : Table :=
  U.flatMap fun s =>
    let l1 := (T.filter fun e =>
      stateEq e.1 s && decide (s.g.getD pa 0 < s.g.getD pb 0)).map Prod.snd
    let l2 := (T.filter fun e =>
      stateEq e.1 ⟨s.g, clearBit s.ib pb, clearBit s.ob pa⟩ && s.ib.getD pb false &&
        s.ob.getD pa false && (e.1.g.getD pa 0 == e.1.g.getD pb 0)).map fun e => e.2 + wt
    let l := l1 ++ l2
    bif 0 < l.length then [(s, maxList l)] else []

def arcStep (U : List State) (pa pb : ℕ) (T : Table) : Table :=
  weightedArcStep 1 U pa pb T

/-- Introduce the arcs between the last position of the bag and the earlier ones. -/
def weightedArcsFold (wt : V × V → ℕ) (U : List State) (cov : V → V → Bool) (B : List V) (v : V) (T : Table) : Table :=
  (List.range (B.length - 1)).foldl
    (fun T k =>
      bif cov v (B.getD k v) then weightedArcStep (wt (v, B.getD k v)) U (B.length - 1) k T
      else bif cov (B.getD k v) v then weightedArcStep (wt (B.getD k v, v)) U k (B.length - 1) T else T) T

def arcsFold (U : List State) (cov : V → V → Bool) (B : List V) (v : V) (T : Table) : Table :=
  weightedArcsFold (fun _ => 1) U cov B v T

/-- The table of a vertex with bag `B = a ++ [v]`: the joins with its children's tables, then
its arcs to its ancestors. -/
def weightedNodeTab (wt : V × V → ℕ) (U : ℕ → List State) (cov : V → V → Bool) (a : List V) (v : V) (childTabs : List Table) :
    Table :=
  weightedArcsFold wt (U (a.length + 1)) cov (a ++ [v]) v
    (childTabs.foldl (fun T Tc => join (U (a.length + 1)) T (forgetTab Tc)) (init (U (a.length + 1))))

def nodeTab (U : ℕ → List State) (cov : V → V → Bool) (a : List V) (v : V) (childTabs : List Table) :
    Table :=
  weightedNodeTab (fun _ => 1) U cov a v childTabs

/-- Equal lists, compared position by position with a default. -/
def eqV (v0 : V) (l l' : List V) : Bool :=
  decide (l.length = l'.length) && (List.range l.length).all fun k => decide (l.getD k v0 = l'.getD k v0)

/-- Position `j` is a child of position `i`: its ancestors are those of `i`, then `i`'s vertex. -/
def isChild (v0 : V) (S : Schedule V) (j i : ℕ) : Bool :=
  decide ((S.getD j (v0, [])).2.length = (S.getD i (v0, [])).2.length + 1) &&
    eqV v0 (S.getD j (v0, [])).2 ((S.getD i (v0, [])).2 ++ [(S.getD i (v0, [])).1])

/-- The tables of all vertices, in the order of the schedule. -/
def weightedStore (wt : V × V → ℕ) (U : ℕ → List State) (cov : V → V → Bool) (v0 : V) (S : Schedule V) : List Table :=
  (List.range S.length).foldl
    (fun st i =>
      let p := S.getD i (v0, [])
      let kids := (List.range i).filter fun j => isChild v0 S j i
      st ++ [weightedNodeTab wt U cov p.2 p.1 (kids.map fun j => st.getD j [])]) []

def store (U : ℕ → List State) (cov : V → V → Bool) (v0 : V) (S : Schedule V) : List Table :=
  weightedStore (fun _ => 1) U cov v0 S

/-- The programme: the sum over the roots of the maxima of their tables. -/
def weightedRun (wt : V × V → ℕ) (U : ℕ → List State) (cov : V → V → Bool) (v0 : V) (S : Schedule V) : ℕ :=
  let st := weightedStore wt U cov v0 S
  ((List.range S.length).filter fun i => (S.getD i (v0, [])).2.length == 0).map
    (fun i => maxList ((st.getD i []).map Prod.snd)) |>.sum

def run (U : ℕ → List State) (cov : V → V → Bool) (v0 : V) (S : Schedule V) : ℕ :=
  weightedRun (fun _ => 1) U cov v0 S

end Program

end HasseJump

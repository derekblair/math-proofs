import URMPostorderGraphTerminals

/-!
Online size tests for terminal assignments. Each of the three choices
owns two unary stacks, unused allowance and excess. Pushing a choice
uses a mark or adds to the excess. Popping it does the reverse. A change
of choice updates two distinct pairs in parallel. Only leaves with no
excess need a cut, and the unused deletion allowance is its budget.
-/
set_option autoImplicit false

namespace URMBitRun.Graph.Limits
open URMSeparator URMSeparator.TerminalSearch Terminals

abbrev Choice := Option Bool
abbrev Counter := Nat × Nat
abbrev Bank := Choice → Counter

def add : Counter → Counter
  | (0,e) => (0,e+1)
  | (s+1,e) => (s,e)

def remove : Counter → Counter
  | (s,0) => (s+1,0)
  | (s,e+1) => (s,e)

def balance (limit used : Nat) : Counter := (limit-used,used-limit)

theorem add_balance (l n : Nat) : add (balance l n) = balance l (n+1) := by
  unfold balance
  cases h : l-n <;> simp only [add, Prod.mk.injEq] <;> omega

theorem remove_balance (l n : Nat) : remove (balance l (n+1)) = balance l n := by
  unfold balance
  cases h : (n+1)-l <;> simp only [remove, Prod.mk.injEq] <;> omega

def allowance (k : Nat) (c : Choice) := if c.isNone then k else 2*k

/-- Used only in the invariant. There is no counting scan at a leaf. -/
def bank (k : Nat) (w : Stack) : Bank := fun c => balance (allowance k c) (w.count c)

def push (x : Choice) (b : Bank) : Bank := fun c => if x = c then add (b c) else b c
def pop (x : Choice) (b : Bank) : Bank := fun c => if x = c then remove (b c) else b c

theorem push_bank (k : Nat) (x : Choice) (w : Stack) :
    push x (bank k w) = bank k (x :: w) := by
  funext c
  by_cases h : x = c <;> simp [push, bank, h, add_balance]

theorem pop_bank (k : Nat) (x : Choice) (w : Stack) :
    pop x (bank k (x :: w)) = bank k w := by
  funext c
  by_cases h : x = c <;> simp [pop, bank, h, remove_balance]

def update (s : State) (b : Bank) : Bank :=
  match s with
  | ⟨.down, _+1, _⟩ => push (some true) b
  | ⟨.up, _, some true :: _⟩ => push (some false) (pop (some true) b)
  | ⟨.up, _, some false :: _⟩ => push none (pop (some false) b)
  | ⟨.up, _, none :: _⟩ => pop none b
  | _ => b

theorem update_bank (k : Nat) (s t : State) (yes : Bool)
    (h : step yes s = some t) : update s (bank k s.stack) = bank k t.stack := by
  unfold step at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals first | contradiction | (subst t; simp [update, pop_bank, push_bank])

def allowed (b : Bank) : Bool :=
  (b none).2 == 0 && (b (some true)).2 == 0 && (b (some false)).2 == 0

def pack (k : Nat) (s : State) := (s, bank k s.stack)

/-- One external reply for a leaf within all limits. -/
def machine (cut : Stack → Nat → Bool) (v : State × Bank) : Option (State × Bank) :=
  let (s,b) := v
  let yes := if offers s == 1 && allowed b then cut s.stack (b none).1 else false
  (step yes s).map fun t => (t, update s b)

def amount (b : Bank) (c : Choice) := (b c).1 + (b c).2

def storage (v : State × Bank) :=
  cells v.1 + amount v.2 none + amount v.2 (some true) + amount v.2 (some false)

theorem bank_size (k : Nat) (w : Stack) :
    amount (bank k w) none + amount (bank k w) (some true) + amount (bank k w) (some false)
      ≤ 5*k + w.length := by
  have eq : w.count none + w.count (some true) + w.count (some false) = w.length := by
    induction w with
    | nil => rfl
    | cons c w ih =>
      rcases c with _ | (_ | _) <;> simp <;> omega
  simp only [amount, bank, balance, allowance, Option.isNone, ite_true, Bool.false_eq_true, ite_false]
  omega

/-! ### Reading the marks back against the terminal list -/

private theorem paint_away (q : Mark) (W : List Nat) (cs : Stack) (x : Nat) (h : x ∉ W) :
    paint W q cs x = q x := by
  induction W generalizing cs q with
  | nil => rfl
  | cons y ys ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      obtain ⟨ne, away⟩ := List.ne_and_not_mem_of_not_mem_cons h
      rw [paint, ih _ _ away, put, ite_eq_right ne]

private theorem paint_map (q : Mark) (W : List Nat) (cs : Stack)
    (nd : W.Nodup) (len : cs.length = W.length) : W.map (paint W q cs) = cs := by
  induction W generalizing q cs with
  | nil => cases cs <;> simp_all
  | cons x xs ih =>
    cases cs with
    | nil => simp at len
    | cons c cs =>
      obtain ⟨away, tail⟩ := List.nodup_cons.mp nd
      rw [List.map_cons, paint, paint_away _ _ _ _ away, ih _ _ tail (by simpa using len)]
      simp [put]

theorem count_marks (W : List Nat) (w : Stack) (nd : W.Nodup) (len : w.length = W.length)
    (c : Choice) : (W.filter fun x => decide (decode W w x = c)).length = w.count c := by
  have h : W.map (decode W w) = w.reverse := paint_map _ W w.reverse nd (by simpa using len)
  rw [← List.count_reverse, ← h, List.count_eq_length_filter, List.filter_map, List.length_map]
  simp only [Function.comp_def, Bool.beq_eq_decide_eq]

def deleted (U : List Nat) (m : Mark) := U.filter fun x => (m x).isNone

theorem count_deleted {U W : List Nat} (hu : U.Nodup) (hw : W.Nodup) (sub : W ⊆ U)
    (w : Stack) (len : w.length = W.length) :
    (deleted U (decode W w)).length = w.count none := by
  rw [← count_marks W w hw len]
  unfold deleted
  apply Nat.le_antisymm
  · apply (hu.sublist List.filter_sublist).length_le_of_subset
    intro x hx
    have hm := (List.mem_filter.mp hx).2
    have mem : x ∈ W := by
      by_cases h : x ∈ W
      · exact h
      · simp [decode, paint_away _ _ _ _ h] at hm
    exact List.mem_filter.mpr ⟨mem, decide_eq_true (Option.isNone_iff_eq_none.mp hm)⟩
  · apply (hw.sublist List.filter_sublist).length_le_of_subset
    intro x hx
    obtain ⟨mem,hm⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub mem, Option.isNone_iff_eq_none.mpr (of_decide_eq_true hm)⟩

/-- Logical client left to implement. It receives the residual budget
and is only called after the three zero tests have passed. -/
def cut (adj : Nat → Nat → Bool) (U W : List Nat) (w : Stack) (r : Nat) : Bool :=
  let m := decode W w
  let Z := deleted U m
  (VertexCut.search adj (U.filter fun x => decide (x ∉ Z))
    (W.filter fun x => decide (m x = some true))
    (W.filter fun x => decide (m x = some false)) r).isSome

variable {U W : List Nat} {adj : Nat → Nat → Bool} {k : Nat}

theorem reply (hu : U.Nodup) (hw : W.Nodup) (sub : W ⊆ U) (w : Stack)
    (len : w.length = W.length) :
    (if allowed (bank k w) then cut adj U W w (bank k w none).1 else false) =
      (trial adj U W k (decode W w)).isSome := by
  let m := decode W w
  let Z := deleted U m
  let A := W.filter fun x => decide (m x = some true)
  let C := W.filter fun x => decide (m x = some false)
  let V := U.filter fun x => decide (x ∉ Z)
  have dz : Z.length = w.count none := count_deleted hu hw sub w len
  have da : A.length = w.count (some true) := count_marks W w hw len _
  have dc : C.length = w.count (some false) := count_marks W w hw len _
  have iff : allowed (bank k w) = true ↔ Z.length ≤ k ∧ A.length ≤ 2*k ∧ C.length ≤ 2*k := by
    rw [dz, da, dc]
    simp [allowed, bank, balance, allowance, Nat.sub_eq_zero_iff_le, and_assoc]
  have rem : (bank k w none).1 = k - Z.length := by rw [dz]; rfl
  rw [rem, ite_cond_congr (propext iff)]
  change (if Z.length ≤ k ∧ A.length ≤ 2*k ∧ C.length ≤ 2*k then
      (VertexCut.search adj V A C (k-Z.length)).isSome else false) =
    (if Z.length ≤ k ∧ A.length ≤ 2*k ∧ C.length ≤ 2*k then
      (match VertexCut.search adj V A C (k-Z.length) with
       | none => none
       | some (extra,p) => some (Z ++ extra,p)) else none).isSome
  split
  · cases VertexCut.search adj V A C (k-Z.length) <;> rfl
  · rfl

def client (adj : Nat → Nat → Bool) (U W : List Nat) (k : Nat) (w : Stack) :=
  trial adj U W k (decode W w)

theorem advance (hu : U.Nodup) (hw : W.Nodup) (sub : W ⊆ U) {s t : State}
    (size : s.todo + s.stack.length = W.length)
    (e : drive (client adj U W k) s = some t) :
    machine (cut adj U W) (pack k s) = some (pack k t) ∧
      t.todo + t.stack.length = W.length := by
  let yes := if offers s == 1 && allowed (bank k s.stack) then
    cut adj U W s.stack (bank k s.stack none).1 else false
  have eq : step yes s = some t := by
    dsimp only [yes]
    obtain ⟨pc,n,w⟩ := s
    cases pc <;> cases n <;> try exact e
    have len : w.length = W.length := by simpa using size
    simp only [offers, beq_self_eq_true, Bool.true_and, reply hu hw sub w len]
    exact e
  refine ⟨?_, (conservation _ _ _ eq).trans size⟩
  change (step yes s).map (fun t => (t, update s (bank k s.stack))) = _
  rw [eq, Option.map_some, update_bank k s t yes eq]
  rfl

private theorem lift (hu : U.Nodup) (hw : W.Nodup) (sub : W ⊆ U) {s t : State} {n : Nat}
    (h : Run (drive (client adj U W k)) s n t)
    (size : s.todo + s.stack.length = W.length) :
    Span (machine (cut adj U W)) storage (5*k + 3*W.length + 2) (pack k s) n (pack k t) := by
  have fits (v : State) (len : v.todo + v.stack.length = W.length) :
      storage (pack k v) ≤ 5*k + 3*W.length + 2 := by
    have := bank_size k v.stack
    unfold storage pack cells
    dsimp only
    omega
  induction h with
  | nil => exact .stop (fits _ size)
  | next e _ ih =>
    obtain ⟨next,sz⟩ := advance hu hw sub size e
    exact .next (fits _ size) next (ih sz)

/-- Same controller schedule, with online overflow tests. The only
external bit left at an admissible leaf is the cut decision. -/
theorem search (adj : Nat → Nat → Bool) (k : Nat) (hu : U.Nodup) (hw : W.Nodup) (sub : W ⊆ U) :
    ∃ n t, Trace (client adj U W k) (start W.length) n t (run adj U W k).1 ∧
      n+2 ≤ 3*(run adj U W k).1+W.length ∧
      Span (machine (cut adj U W)) storage (5*k+3*W.length+2)
        (pack k (start W.length)) n (pack k t) ∧
      machine (cut adj U W) (pack k t) = none ∧
      match (run adj U W k).2 with
      | none => t = ⟨.up, W.length, []⟩ ∧ n+2 = 3*3^W.length
      | some z => t.pc = .hit ∧ client adj U W k t.stack = some z := by
  obtain ⟨n,t,h,b,out⟩ := Terminals.search adj U W k
  refine ⟨n,t,h,b,lift hu hw sub h.run rfl,?_⟩
  cases res : (run adj U W k).2 <;> rw [res] at out
  · obtain ⟨rfl,hn,eq⟩ := out
    exact ⟨rfl,rfl,by rw [hn,eq]⟩
  · obtain ⟨v,rfl,hv⟩ := out
    exact ⟨rfl,rfl,hv⟩

end URMBitRun.Graph.Limits

#print axioms URMBitRun.Graph.Limits.update_bank
#print axioms URMBitRun.Graph.Limits.machine
#print axioms URMBitRun.Graph.Limits.bank_size
#print axioms URMBitRun.Graph.Limits.count_marks
#print axioms URMBitRun.Graph.Limits.count_deleted
#print axioms URMBitRun.Graph.Limits.reply
#print axioms URMBitRun.Graph.Limits.advance
#print axioms URMBitRun.Graph.Limits.search

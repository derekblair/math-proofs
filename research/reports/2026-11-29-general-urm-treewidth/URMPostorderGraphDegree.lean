import URMPostorderGraphSimple

/-!
Selected-edge guards for the actual numbered tree. A choice is made
per record. Only its bit, the slots, the two masks and the signed score
are used at the edge. Counts are total even on rejecting runs, but on
acceptance every slot count fits in a bit. This proves the ordinary
matching test, without the forest test for unique restriction.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Degree
open URMSeparator
variable {p w t : Nat}

def hits {α : Type} [DecidableEq α] (take : Bool) (a b x : α) : Nat :=
  if take then (if a = x then 1 else 0) + (if b = x then 1 else 0) else 0

def mask (take req allow : Bool) : Bool := if take then allow else !req

def weight (take : Bool) (z : Int) : Int := if take then z else 0

abbrev Choice (p w : Nat) := Row p w → Bool

variable (pick : Choice p w)

def degree (es : List (Row p w)) (x : Nat) :=
  (es.map fun e => hits (pick e) (names e).1 (names e).2 x).sum

def score (es : List (Row p w)) :=
  (es.map fun e => weight (pick e) e.2.2.2.toInt).sum

def Matching (es : List (Row p w)) : Prop :=
  (∀ e ∈ es, mask (pick e) e.2.1 e.2.2.1 = true) ∧ ∀ x, degree pick es x ≤ 1

structure State (t : Nat) where
  load : Fin (t+1) → Nat
  ok : Bool
  total : Int

def bounded (f : Fin (t+1) → Nat) :=
  (List.finRange (t+1)).all fun i => decide (f i ≤ 1)

def forget (i : Fin (t+1)) (s : State t) : State t :=
  {s with load := fun j => if i = j then 0 else s.load j}

def edge (i j : Fin (t+1)) (take req allow : Bool) (z : Int) : State t :=
  let f := hits take i j
  ⟨f,mask take req allow && bounded f,weight take z⟩

def merge (s u : State t) : State t :=
  let f := fun i => s.load i + u.load i
  ⟨f,s.ok && u.ok && bounded f,s.total + u.total⟩

def run : Script.Code p w t → State t
  | .leaf => ⟨fun _ => 0,true,0⟩
  | .add _ _ d => run d
  | .drop _ i d => forget i (run d)
  | .edge e i j d => merge (run d) (edge i j (pick e) e.2.1 e.2.2.1 e.2.2.2.toInt)
  | .join l q => merge (run l) (run q)

variable {pick} {r : Slots.Map t} {b v : Slots.Region}
  {es xs ys : List (Row p w)} {s u : State t}

structure Tracks (pick : Choice p w) (es : List (Row p w)) (r : Slots.Map t)
    (b : Slots.Region) (s : State t) : Prop where
  live : ∀ x, b x → s.load (r x) = degree pick es x
  used : ∀ i, s.load i ≠ 0 → ∃ x, b x ∧ r x = i

structure Exact (pick : Choice p w) (es : List (Row p w)) (r : Slots.Map t)
    (b : Slots.Region) (s : State t) : Prop extends Tracks pick es r b s where
  test : s.ok = true ↔ Matching pick es
  value : s.total = score pick es

theorem Tracks.bound (h : Tracks pick es r b s) :
    bounded s.load = true ↔ ∀ x, b x → degree pick es x ≤ 1 := by
  simp only [bounded,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro all x hx
    rw [← h.live x hx]
    exact all _ (List.mem_finRange _)
  · intro all i _
    by_cases eq : s.load i = 0
    · omega
    obtain ⟨x,hx,rfl⟩ := h.used i eq
    rw [h.live x hx]
    exact all _ hx

theorem Exact.bit (h : Exact pick es r b s) (ok : s.ok = true) (i : Fin (t+1)) :
    s.load i ≤ 1 := by
  have a := h.toTracks.bound.mpr (fun x _ => (h.test.mp ok).2 x)
  exact of_decide_eq_true ((List.all_eq_true.mp a) i (List.mem_finRange i))

theorem plus (x : Nat) :
    degree pick (xs ++ ys) x = degree pick xs x + degree pick ys x := by
  simp only [degree,List.map_append,List.sum_append_nat]

/-- A conflict across two pieces can only occur at a live name. -/
theorem Exact.merge (l : Exact pick xs r b s) (q : Exact pick ys r b u)
    (cross : ∀ x, degree pick xs x ≠ 0 → degree pick ys x ≠ 0 → b x) :
    Exact pick (xs ++ ys) r b (Degree.merge s u) := by
  have tr : Tracks pick (xs ++ ys) r b (Degree.merge s u) := by
    constructor
    · intro x hx
      change s.load (r x) + u.load (r x) = _
      rw [l.live x hx,q.live x hx,plus]
    · intro i hi
      change s.load i + u.load i ≠ 0 at hi
      by_cases zero : s.load i = 0
      · exact q.used i (by omega)
      exact l.used i zero
  refine ⟨tr,?_,?_⟩
  · change (s.ok && u.ok && bounded (Degree.merge s u).load) = true ↔ _
    rw [Bool.and_eq_true,Bool.and_eq_true,l.test,q.test,tr.bound]
    constructor
    · rintro ⟨⟨⟨mx,dx⟩,⟨my,dy⟩⟩,live⟩
      constructor
      · intro e m
        exact (List.mem_append.mp m).elim (mx e) (my e)
      · intro x
        by_cases a : degree pick xs x = 0
        · rw [plus,a,Nat.zero_add]; exact dy x
        by_cases c : degree pick ys x = 0
        · rw [plus,c,Nat.add_zero]; exact dx x
        exact live x (cross x a c)
    · rintro ⟨m,d⟩
      refine ⟨⟨⟨fun e h => m e (List.mem_append_left _ h),?_⟩,
        ⟨fun e h => m e (List.mem_append_right _ h),?_⟩⟩,fun x _ => d x⟩
      all_goals intro x; have le := d x; rw [plus] at le; omega
  · change s.total + u.total = _
    rw [l.value,q.value,score,score,score,List.map_append,List.sum_append_int]

theorem endpoints {e : Row p w} (a : b (names e).1) (c : b (names e).2)
    (x : Nat) (h : degree pick [e] x ≠ 0) : b x := by
  by_cases u : (names e).1 = x
  · exact u ▸ a
  by_cases z : (names e).2 = x
  · exact z ▸ c
  simp [degree,hits,u,z] at h

private theorem single (e : Row p w) (a : b (names e).1) (c : b (names e).2)
    (safe : Slots.Injects r b) :
    Exact pick [e] r b (edge (r (names e).1) (r (names e).2)
      (pick e) e.2.1 e.2.2.1 e.2.2.2.toInt) := by
  let z := edge (r (names e).1) (r (names e).2) (pick e) e.2.1 e.2.2.1 e.2.2.2.toInt
  have tr : Tracks pick [e] r b z := by
    constructor
    · intro x hx
      have eq (y : Nat) (hy : b y) : r y = r x ↔ y = x :=
        ⟨safe y hy x hx,congrArg r⟩
      simp [z,edge,degree,hits,eq _ a,eq _ c]
    · intro i hi
      by_cases l : r (names e).1 = i
      · exact ⟨_,a,l⟩
      by_cases q : r (names e).2 = i
      · exact ⟨_,c,q⟩
      simp [z,edge,hits,l,q] at hi
  refine ⟨tr,?_,?_⟩
  · change (mask (pick e) e.2.1 e.2.2.1 && bounded z.load) = true ↔ _
    rw [Bool.and_eq_true,tr.bound,Matching]
    simp only [List.mem_singleton,forall_eq]
    constructor
    · rintro ⟨m,d⟩
      refine ⟨m,fun x => ?_⟩
      by_cases eq : degree pick [e] x = 0
      · omega
      exact d x (endpoints a c x eq)
    · exact fun h => ⟨h.1,fun x _ => h.2 x⟩
  · simp [edge,score]

theorem inside {d : Script.Code p w t} (ok : Slots.Legal names d r b v es)
    (x : Nat) (nz : degree pick es x ≠ 0) : v x := by
  induction ok with
  | leaf => exact False.elim (nz rfl)
  | add _ _ _ _ ih => exact .inr (ih nz)
  | drop _ _ _ ih => exact ih nz
  | @edge _ _ _ _ rs e a c h ih =>
    rw [plus] at nz
    by_cases l : degree pick rs x = 0
    · exact (Simple.views h).2.2.2 x (endpoints a c x (by omega : degree pick [e] x ≠ 0))
    exact ih l
  | @join _ _ _ _ _ _ ls _ _ _ _ il iq =>
    rw [plus] at nz
    by_cases l : degree pick ls x = 0
    · exact .inr (iq (by omega))
    exact .inl (il l)
  | change _ _ ih => exact ih nz

/-- Slot reuse is safe even if a forgotten name has nonzero degree.
The next occupant starts at zero by freshness and injectivity. -/
theorem exact_run (pick : Choice p w) {d : Script.Code p w t}
    (ok : Slots.Legal names d r b v es) : Exact pick es r b (run pick d) := by
  induction ok with
  | leaf =>
    rw [run]
    exact ⟨⟨fun _ _ => rfl,fun _ h => False.elim (h rfl)⟩,
      by simp [Matching,degree],rfl⟩
  | @add d r b v es x fresh safe h ih =>
    rw [run]
    refine ⟨⟨?_,?_⟩,ih.test,ih.value⟩
    · intro y hy
      rcases hy with eq|hy
      · subst x
        have zero : degree pick es y = 0 := by
          apply Classical.byContradiction
          intro nz
          exact fresh (inside h y nz)
        rw [zero]
        apply Classical.byContradiction
        intro nz
        obtain ⟨z,hz,eq⟩ := ih.used _ nz
        have same := safe z (.inr hz) y (.inl rfl) eq
        exact fresh ((Simple.views h).2.2.2 y (same ▸ hz))
      exact ih.live _ hy
    · intro i hi
      obtain ⟨z,hz,eq⟩ := ih.used i hi
      exact ⟨z,.inr hz,eq⟩
  | @drop d r b v es x hit h ih =>
    rw [run]
    refine ⟨⟨?_,?_⟩,ih.test,ih.value⟩
    · intro y hy
      have ne : r x ≠ r y := fun eq => hy.2 (h.injects _ hit _ hy.1 eq).symm
      simp only [forget,ne,ite_false,ih.live y hy.1]
    · intro i hi
      change (if r x = i then 0 else (run pick d).load i) ≠ 0 at hi
      by_cases eq : r x = i
      · simp [eq] at hi
      rw [ite_eq_right eq] at hi
      obtain ⟨y,hy,ey⟩ := ih.used i hi
      exact ⟨y,⟨hy,fun same => eq ((congrArg r same.symm).trans ey)⟩,ey⟩
  | edge e a c h ih =>
    rw [run]
    exact ih.merge (single e a c h.injects) (fun x _ => endpoints a c x)
  | join cross l q il iq =>
    rw [run]
    exact il.merge iq (fun x a c => cross x (inside l x a) (inside q x c))
  | change eq _ ih =>
    refine ⟨⟨?_,?_⟩,ih.test,ih.value⟩
    · intro x hx
      rw [← eq x hx,ih.live x hx]
    · intro i hi
      obtain ⟨x,hx,e⟩ := ih.used i hi
      exact ⟨x,hx,(eq x hx).symm.trans e⟩

private theorem sum_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a c => exact a.trans c

theorem root (pick : Choice p w) (es : List (Row p w)) :
    let s := run pick (tree es)
    (s.ok = true ↔ Matching pick es) ∧ s.total = score pick es ∧ ∀ i, s.load i = 0 := by
  obtain ⟨_,_,_,_,perm,_⟩ := Build.grouping names es
  have a := exact_run pick (Slots.number_ok names (Build.group names es).2.2)
  dsimp only [tree]
  refine ⟨a.test.trans ?_,a.value.trans (sum_perm (perm.map fun e => weight (pick e) e.2.2.2.toInt)),?_⟩
  · have eq (x : Nat) : degree pick (Build.group names es).2.2.rows x = degree pick es x :=
      (perm.map fun e => hits (pick e) (names e).1 (names e).2 x).sum_nat
    simp only [Matching,perm.mem_iff,eq]
  · intro i
    apply Classical.byContradiction
    intro nz
    obtain ⟨_,hx,_⟩ := a.used i nz
    simp [Slots.mem] at hx

def required : Choice p w := fun e => e.2.1

/-- Any feasible matching contains all required occurrences. Deleting
its optional edges gives a canonical witness for ordinary feasibility. -/
theorem minimal (h : Matching pick es) : Matching required es := by
  constructor
  · intro e m
    have maskOk := h.1 e m
    unfold required mask
    unfold mask at maskOk
    cases a : pick e <;> cases c : e.2.1 <;> simp only [a,c] at maskOk <;> simp_all
  · intro x
    suffices le : degree required es x ≤ degree pick es x from Nat.le_trans le (h.2 x)
    have masks := h.1
    clear h
    induction es with
    | nil => exact Nat.le_refl _
    | cons e es ih =>
      have tail := ih (fun y m => masks y (List.mem_cons_of_mem _ m))
      have first : hits (required e) (names e).1 (names e).2 x ≤
          hits (pick e) (names e).1 (names e).2 x := by
        have m := masks e List.mem_cons_self
        unfold required hits
        unfold mask at m
        cases a : pick e <;> cases c : e.2.1 <;> simp only [a,c] at m <;> simp_all
      exact Nat.add_le_add first tail

theorem feasible (es : List (Row p w)) :
    (run required (tree es)).ok = true ↔ ∃ pick, Matching pick es :=
  (root required es).1.trans ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => minimal h⟩

end URMBitRun.Graph.Degree

#print axioms URMBitRun.Graph.Degree.Tracks.bound
#print axioms URMBitRun.Graph.Degree.Exact.bit
#print axioms URMBitRun.Graph.Degree.Exact.merge
#print axioms URMBitRun.Graph.Degree.plus
#print axioms URMBitRun.Graph.Degree.endpoints
#print axioms URMBitRun.Graph.Degree.inside
#print axioms URMBitRun.Graph.Degree.exact_run
#print axioms URMBitRun.Graph.Degree.root
#print axioms URMBitRun.Graph.Degree.minimal
#print axioms URMBitRun.Graph.Degree.feasible

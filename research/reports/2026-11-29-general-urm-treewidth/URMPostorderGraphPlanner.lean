import URMPostorderGraphRepeat

/-!
Run the bag search from a packet. At the entry to the first separator
the guess and vertex count have just been handed to Allowances.
Redirect those two stacks to the backup pass before doing any work.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Planner
open URMSeparator
open Trial (Word)
variable {p w : Nat}

inductive State where
  | front (s : First.State)
  | search (a : First.Park) (s : Guess.State)

def ready : First.State → Option State
  | .call a (.setup x v) =>
    if v.pc = .load ∧ v.spent = 0 then
      some (.search a (Guess.start ⟨v.guess,x.clock,x.rows,x.input⟩ ⟨v.vertices,x.dict⟩))
    else none
  | _ => none

def step : State → Option State
  | .front s => match ready s with
    | some y => some y
    | none => (First.step s).map .front
  | .search a s => (Guess.step s).map (.search a)

def start (bits : Word) := State.front (First.start bits)

def Fits (b : Nat) : State → Prop
  | .front s => ∃ n, n+1 ≤ b ∧ First.Fits n s
  | .search a s => ∃ n, a.cells+n+1 ≤ b ∧ Guess.Fits n s

/-- Once the allowance loader moves, every return to load or extra
has a spent mark. No later phase reenters setup. -/
private def late : First.State → Prop
  | .call _ (.setup _ v) => (v.pc = .load ∨ v.pc = .extra) → v.spent ≠ 0
  | .call .. => True
  | _ => False

private theorem progress (s t : First.State) (e : First.step s = some t)
    (h : late s ∨ ready s ≠ none) : late t := by
  cases s with
  | front | pair => simp [late,ready] at h
  | call a s =>
    obtain ⟨u,l,rfl⟩ := Option.map_eq_some_iff.mp e
    cases s with
    | setup x v =>
      cases m : Allowances.step v with
      | some y =>
        simp only [Separate.step,m,Option.some.injEq] at l
        subst u
        simp only [late,ready] at h ⊢
        unfold Allowances.step at m
        split at m <;> repeat' split at m
        all_goals simp only [Option.some.injEq,reduceCtorEq] at m
        all_goals first | contradiction | (subst y; simp_all)
      | none =>
        simp only [Separate.step,m] at l
        split at l <;> repeat' split at l
        all_goals cases l <;> trivial
    | search | read | reset | done =>
      simp only [Separate.step] at l
      repeat' split at l
      all_goals cases l <;> trivial

private theorem persists {s t : First.State} {n : Nat} (r : Run First.step s n t)
    (h : late s) : late t := by
  induction r with
  | nil => exact h
  | next e _ ih => exact ih (progress _ _ e (.inl h))

private theorem redirect {s t : First.State} {n b : Nat}
    (r : Segment First.step (First.Fits b) s n t) (h : ¬late t) :
    Segment step (Fits (b+1)) (.front s) n (.front t) := by
  induction r with
  | nil => exact .nil _
  | @next x y z n f e tail ih =>
    have eq : ready x = none := by
      by_cases a : ready x = none
      · exact a
      exact False.elim (h (persists tail.run (progress _ _ e (.inr a))))
    exact .next ⟨b,Nat.le_refl _,f⟩ (by simp only [step,eq,e,Option.map_some]) (ih h)

def time (N p m d j : Nat) := 7*N+3+Index.work N+2*(m*p)+5+Guess.total p m d j
def space (N s p m d j : Nat) := First.space N s p m d+Guess.storage p m d j+1

def finish (es : List (Row p w)) (tail : Word) (j : Nat) (o : Frame.Stack) :=
  State.search (First.parked es tail)
    (.done (Descent.context es j) (Frame.item (Labels.labels es)) o)

theorem halt (es : List (Row p w)) (tail : Word) (j : Nat) (o : Frame.Stack) :
    step (finish es tail j o) = none := rfl

/-- The only initial data are the packet and arbitrary suffix. Both
ceilings use the actual accepted guess. Each space unit reserves three bits. -/
theorem pass (es : List (Row p w)) (tail : Word) :
    let N := (packet es).length
    let u := Build.labels names es
    let a := Build.search (Build.graph names es) u
    let b := space N tail.length p es.length u.length a.2.1
    ∃ n o, n ≤ time N p es.length u.length a.2.1 ∧
      Run step (start (packet es ++ tail)) n (finish es tail a.2.1 o) ∧
      Traversal.Written p a.2.2 [] o ∧ 1 ≤ a.2.1 ∧ a.2.1 ≤ Build.treewidth names es+1 ∧
      Ordinary.Witness (Build.graph names es) u (4*a.2.1+1) a.2.2.ordinary ∧
      ∀ i z, Run step (start (packet es ++ tail)) i z → i ≤ n ∧ Fits b z := by
  let N := (packet es).length
  let U := Labels.labels es
  let a := Build.search (Build.graph names es) (Reply.ids U)
  let B := First.space N tail.length p es.length U.length
  let K := Guess.storage p es.length U.length a.2.1
  let M := B+K+1
  let x := First.parked es tail
  let t := First.State.call x (Separate.start 1 (Preparation.file es U))
  have nd : (Reply.ids U).Nodup := by
    rw [Reply.ids,Labels.eq_labels,Build.labels]; exact Shape.distinct_nodup _
  obtain ⟨n,l,r,h⟩ := First.front es tail
  have init : First.Fits B t := by
    refine ⟨_,h,?_⟩
    simp only [Separate.start,Separate.Fits,Preparation.file,Preparation.File.cells,
      Allowances.start,Allowances.cells,Separate.space,Schedule.space,Weave.endpoints,
      Query.tape_length,Dict.length_file,U]
    omega
  have pre := redirect r (by
    intro bad
    exact bad (.inl rfl) rfl)
  have widen : ∀ s, Fits (B+1) s → Fits M s := by
    intro s hs
    cases s <;> simp only [Fits] at hs ⊢ <;> obtain ⟨v,e,f⟩ := hs <;>
      exact ⟨v,by unfold M; omega,f⟩
  have beginRun := pre.embed (g := step) (Q := Fits M) id widen (fun _ _ e => e)
  have keep : x.cells+K+1 ≤ M := by
    change x.cells+_+2 ≤ B at h
    unfold M; omega
  obtain ⟨m,o,c,q,endFit,written⟩ := Guess.search es nd
  have search := q.embed (g := step) (Q := Fits M) (State.search x)
    (fun _ ok => ⟨K,keep,ok⟩) (by intro s t e; simp only [step,e,Option.map_some])
  have full := beginRun.append (.next (widen _ ⟨B,Nat.le_refl _,init⟩) rfl search)
  obtain ⟨_,lo,hi,good⟩ := Build.bags names es
  have eq : Build.labels names es = Reply.ids U := (Labels.eq_labels es).symm
  rw [eq] at lo hi good ⊢
  have len : (Reply.ids U).length = U.length := List.length_map _
  dsimp only
  rw [len]
  refine ⟨_,o,?_,full.run,written,lo,hi,good,?_⟩
  · change m ≤ Guess.total p es.length U.length a.2.1 at c
    change n ≤ 7*N+3+Index.work N+2*(es.length*p)+4 at l
    change n+(m+1) ≤ time N p es.length U.length a.2.1
    unfold time; omega
  · intro i z u
    have le := (full.run.split (halt es tail a.2.1 o) u).1
    exact ⟨le,full.prefixBound ⟨K,keep,endFit⟩ u le⟩

end URMBitRun.Graph.Planner

#print axioms URMBitRun.Graph.Planner.step
#print axioms URMBitRun.Graph.Planner.Fits
#print axioms URMBitRun.Graph.Planner.halt
#print axioms URMBitRun.Graph.Planner.pass

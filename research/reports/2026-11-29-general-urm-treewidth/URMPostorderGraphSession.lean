import URMPostorderGraphOffers

/-!
Run from the packet through the last trial with a concrete return
desk. Preserve the exact physical result so a downstream reader can
consume the waiting stack directly.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Session
open Trial Script Handoff Width
variable {σ β α : Type} {p w U L P T R : Nat}

def time (es : List (Row p w)) (tail : Word) (U T : Nat) :=
  let N := (packet es).length
  let k := total (width es+1)
  let D := (tree es).nodes
  7*N+Index.work N+Resume.time es+U+(Clocks.envelope N+tail.length)+7+D*cycle k+(D*2^k)*T

def limit (es : List (Row p w)) (tail : Word) (L : Nat) :=
  max (Handoff.space es tail L) (Clocks.envelope (packet es).length+tail.length+12)

def peak (es : List (Row p w)) (tail : Word) (L P : Nat) :=
  max (limit es tail L) ((tree es).nodes+total (width es+1)+2+allowance tail.reverse P)+2

private theorem folds (a : Word → Desk β → Desk β) (us : List Word) (d : Desk β) (s : Word) :
    us.foldr (effect (σ := σ) a) (pack s d) = pack s (us.foldr a d) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.foldr_cons,List.foldr_cons,ih,effect,unpack]
    rfl

theorem play (a : Writer σ) (v : β → Nat) (es : List (Row p w)) (tail : Word)
    {f : Handler (Desk β)} {good : Desk β → Prop} {act : Word → Desk β → Desk β}
    (write : Produces a es tail U L)
    (h : Service f (Handoff.cells v) (total (width es+1)) P T good act)
    (hx : good (empty (tree es))) :
    let k := total (width es+1)
    let z := (rounds k (tree es).nodes).foldr act (empty (tree es))
    ∃ n, n ≤ time es tail U T ∧
      Run (run a f) (Setup.input es tail) n (.solve (Trial.start 0 k,pack tail.reverse z)) ∧
      ∀ i s, Run (run a f) (Setup.input es tail) i s →
        i ≤ n ∧ Process.space (Index.used (cost a v)) s ≤ peak es tail L P := by
  let B := limit es tail L
  let g := Handoff.step (β := β) a
  let b := Handoff.live a v
  let x : Index.Aux (Payload σ β) := Index.init .idle
  let make := Index.route (search (β := β) a)
  have initial : Good tail.reverse good (Clocks.client tail (tree es) x) := ⟨_,hx,rfl⟩
  have eq : Clocks.client tail (tree es) x = pack tail.reverse (empty (tree es)) := rfl
  obtain ⟨i,hi,r⟩ := Index.populate (search a) (cost a v) .idle es tail
  obtain ⟨j,hj,q⟩ := planning a v es tail write
  obtain ⟨k,hk,u⟩ := Clocks.produce make (Index.cost (cost a v)) es tail (tree es) x
  obtain ⟨l,hl,z⟩ := Clocks.install make (Index.cost (cost a v)) es tail (tree es) x
  obtain ⟨price,clock,serial⟩ := Clocks.polynomial es tail.length 12
  have fixed : Index.cost (cost a v) x = 12 := rfl
  rw [fixed] at u z
  have front := r.lift (g := g) (space := b) (limit := B) id
    (fun _ h => Nat.le_trans h (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    (fun _ _ h => h)
  have plan := q.lift (g := g) (space := b) (limit := B) id
    (fun _ h => Nat.le_trans h (Nat.le_max_left _ _)) (fun _ _ h => h)
  have emit := u.lift (g := g) (space := b) (limit := B) id
    (fun _ h => Nat.le_trans h (Nat.le_trans serial (Nat.le_max_right _ _))) (fun _ _ h => h)
  have setup := z.lift (g := g) (space := b) (limit := B) id
    (fun _ h => Nat.le_trans h (Nat.le_trans clock (Nat.le_max_right _ _))) (fun _ _ h => h)
  obtain ⟨n,le,trace,bound⟩ := Setup.execute es tail
    (bits := Clocks.bits (Index.cost (cost a v))) (z := Index.boot .idle)
    (rest := Clocks.step make) (L := B)
    (d := (tree es).nodes) (j := key (width es+1)) (h := proposal (width es+1))
    (x := Clocks.client tail (tree es) x)
    (((front.append plan).append emit).append setup) (Clocks.stop make tail (tree es) x)
    (Handoff.service a v tail.reverse h) initial
  rw [eq,folds] at trace
  refine ⟨n,?_,trace,fun i s r => ?_⟩
  · have hl' : l ≤ Clocks.time (packet es).length tail.length
        (Tape.file (tree es)).length (width es+1) := hl
    simp only [time,total]
    omega
  obtain ⟨early,room⟩ := bound i s r
  refine ⟨early,Nat.le_trans room ?_⟩
  have size : Clocks.bits (Index.cost (cost a v)) (Index.boot .idle) = 21 := rfl
  rw [size]
  unfold B peak limit Handoff.space Index.limit total
  omega

/-- Only the mask writer and the local computation up to the post state
remain as run hypotheses. The service law, all cursor handoffs, stack
invariants and the equality of the final physical files follow. -/
theorem execute (a : Writer σ) (es : List (Row p w)) (tail : Word)
    {f : Dispatch.Worker α} {v : α → Nat}
    {best : Keyed.Best} {branch : Keyed.Branch (width es) (key (width es+1))}
    (write : Produces a es tail U L)
    (lim : Ledger.Limited best branch R)
    (run : Dispatch.Computes f v best branch w (proposal (width es+1)) R
      (tree es).nodes (Tape.file (tree es)).length P T) :
    let k := total (width es+1)
    let j := key (width es+1)
    let D := (tree es).nodes
    let C := (Tape.file (tree es)).length
    let root := table (Keyed.rules best branch) (proposal (width es+1)) (tree es)
    let desk := Commit.result (σ := α) w (([] : List (Cmd (width es))),[root]) []
    let step := Handoff.run a (Commit.handle (Dispatch.route f))
    ∃ n, n ≤ time es tail U (Dispatch.delay j R C T) ∧
      Run step (Setup.input es tail) n (.solve (Trial.start 0 k,pack tail.reverse desk)) ∧
      ∀ i s, Run step (Setup.input es tail) i s →
        i ≤ n ∧ Process.space (Index.used (cost a (Commit.bits v))) s ≤
          peak es tail L (Dispatch.charge (width es) j R D C P) := by
  obtain ⟨n,le,r,b⟩ := play a (Commit.bits v) es tail write (Dispatch.service lim run)
    (Dispatch.mounted (tree es) _ _)
  have root := Offers.root (σ := α) lim (proposal (width es+1)) (tree es)
  have eq := congrArg (fun desk => Run (Handoff.run a (Commit.handle (Dispatch.route f)))
    (Setup.input es tail) n (.solve (Trial.start 0 (total (width es+1)),pack tail.reverse desk))) root
  exact ⟨n,le,Eq.mp eq r,b⟩

end URMBitRun.Graph.Session

#print axioms URMBitRun.Graph.Session.play
#print axioms URMBitRun.Graph.Session.execute

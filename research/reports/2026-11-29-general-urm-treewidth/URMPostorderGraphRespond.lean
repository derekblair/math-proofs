import URMPostorderGraphCompetition
import URMPostorderGraphSession

/-!
Append the reply pass to the physical solve. The query word and unary
padding clock stay parked until the last command has closed. On the
verified path the two old operands are single row ends and the script
and accumulator are empty. Drain the slot and trial clocks before
reading the saved root table. No query or reply reaches the worker.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Respond
open Trial Script
variable {σ β : Type} {j p w t k n L R U P T : Nat}

abbrev Client (σ β : Type) := Handoff.ClientOf σ (Commit.Store β)
abbrev Phase (σ β : Type) := Process.Phase (Client σ β)

inductive State (σ β : Type) where
  | play (x : Phase σ β) (q : Word) (v : Nat)
  | drain (saved marks : Word) (b : Nat) (s : Readout.State)
  | probe (saved : Word) (s : Readout.State)

def step (g : Phase σ β → Option (Phase σ β)) : State σ β → Option (State σ β)
  | .play x q v => match g x with
    | some y => some (.play y q v)
    | none => match x with
      | .solve (c,y) => (Readout.prepare y q v).map
          (fun s => .drain y.2.2.saved c.bits y.2.2.slots s)
      | _ => none
  | .drain saved marks (b+1) s => some (.drain saved marks b s)
  | .drain saved (_::marks) 0 s => some (.drain saved marks 0 s)
  | .drain saved [] 0 s => some (.probe saved s)
  | .probe saved s => (Readout.step s).map (.probe saved)

def cells (charge : Client σ β → Nat) : State σ β → Nat
  | .play x q v => Process.space charge x + q.length + v + 2
  | .drain saved marks b s => saved.length + marks.length + b + Readout.cells s + 2
  | .probe saved s => saved.length + Readout.cells s + 2

private theorem discard (g : Phase σ β → Option (Phase σ β)) (charge : Client σ β → Nat)
    (saved marks : Word) (b : Nat) (s : Readout.State)
    (ok : saved.length + marks.length + b + Readout.cells s + 2 ≤ L) :
    Span (step g) (cells charge) L (.drain saved marks b s) (b+marks.length+1)
      (.probe saved s) := by
  induction b with
  | zero =>
    rw [Nat.zero_add]
    induction marks with
    | nil =>
      refine .next ok rfl (.stop ?_)
      simp only [cells,List.length_nil] at *
      omega
    | cons x marks ih =>
      rw [List.length_cons] at ok ⊢
      exact .next ok rfl (ih (by omega))
  | succ b ih =>
    rw [Nat.succ_add]
    exact .next ok rfl (ih (by omega))

private theorem covered {g : Phase σ β → Option (Phase σ β)}
    {charge : Client σ β → Nat} {x y : Phase σ β} (r : Run g x n y)
    (ok : ∀ i s, Run g x i s → Process.space charge s ≤ L) :
    Span g (Process.space charge) L x n y := by
  induction r with
  | nil => exact .stop (ok _ _ (.nil _))
  | next e _ ih => exact .next (ok _ _ (.nil _)) e (ih fun _ _ u => ok _ _ (.next e u))

def extra (b k j R : Nat) :=
  b+k+2+Readout.time R j (Ledger.frame j R) (2^j)

def peak (L s b k j R : Nat) :=
  max (L+j+R+2) (s+k+b+Readout.space R j (Ledger.frame j R) 0+2)

def desk (σ β : Type) (saved : Word) (w t : Nat) (x : Table) : Client σ β :=
  Handoff.pack saved (Commit.result w (([] : List (Cmd t)),[x]) [])

/-- The extension needs the actual resident table on the waiting
stack. Equality of the abstract decoder alone would not suffice. -/
theorem append (g : Phase σ β → Option (Phase σ β)) (charge : Client σ β → Nat)
    (best : Keyed.Best) (branch : Keyed.Branch t j) (h : Nat)
    (d : Code p w t) (q : BitVec j) (saved : Word) (x : Phase σ β)
    (lim : Ledger.Limited best branch R)
    (run : Span g (Process.space charge) L x n
      (.solve (Trial.start 0 k,desk σ β saved w t (table (Keyed.rules best branch) h d))))
    (stop : g (.solve (Trial.start 0 k,
      desk σ β saved w t (table (Keyed.rules best branch) h d))) = none) :
    let out := Readout.answer best branch h q R d
    let z := State.probe (σ := σ) (β := β) saved (Readout.finish [] out)
    ∃ i, i ≤ n + extra (t+1) k j R ∧
      Span (step g) (cells charge) (peak L saved.length (t+1) k j R)
        (.play x (word q) R) i z ∧ step g z = none := by
  intro out z
  let B := peak L saved.length (t+1) k j R
  let y := table (Keyed.rules best branch) h d
  let c := desk σ β saved w t y
  obtain ⟨m,s,init,le,r,endStep⟩ := Readout.root (σ := σ) (β := β) best branch h q R d saved
  obtain ⟨rows,sz,_⟩ := Readout.formatted best branch h q d lim
  have fit : Switch.size y ≤ Ledger.frame j R := by
    unfold y
    rw [sz]
    exact Nat.mul_le_mul_right _ rows
  have more : Readout.space R j (Switch.size y) 0 ≤
      Readout.space R j (Ledger.frame j R) 0 := by unfold Readout.space; omega
  have first := run.lift (g := step g) (space := cells charge) (limit := B)
    (fun a => State.play a (word q) R)
    (by intro a ha; simp only [cells,length_word,B,peak]; omega)
    (by intro a b e; simp only [step,e])
  have prep : Readout.prepare c (word q) R = some s := init
  have join : step g (.play (.solve (Trial.start 0 k,c)) (word q) R) =
      some (.drain saved (ones k) (t+1) s) := by
    rw [step,stop]
    change (Readout.prepare c (word q) R).map
      (fun u => State.drain saved (ones k) (t+1) u) = _
    rw [prep]
    rfl
  have startFit : Readout.cells s ≤ Readout.space R j (Switch.size y) 0 :=
    r.bound (.nil _) (Nat.zero_le _)
  have len : (ones k).length = k := List.length_replicate
  have next := discard (L := B) g charge saved (ones k) (t+1) s (by unfold B peak; omega)
  have last := r.lift (g := step g) (space := cells charge) (limit := B)
    (State.probe saved)
    (by
      intro a ha
      change Readout.cells a ≤ Readout.space R j (Switch.size y) 0 at ha
      simp only [cells,B,peak]
      omega)
    (by intro a b e; simp only [step,e,Option.map_some])
  have all := first.append (.next (first.bound first.run (Nat.le_refl _)) join (next.append last))
  refine ⟨_,?_,all,?_⟩
  · change m ≤ Readout.time R j (Switch.size y) y.length at le
    change y.length ≤ 2^j at rows
    unfold extra
    unfold Readout.time at le ⊢
    omega
  · simp only [z,out,step,endStep,Option.map_none]

/-- Packet and parked query to the ordered competition at the root.
The mask writer, the local update worker and the local fixed-width
conditions remain hypotheses. -/
theorem execute (a : Handoff.Writer σ) (es : List (Row p w)) (tail : Word)
    (q : BitVec (Width.key (width es+1)))
    {f : Dispatch.Worker β} {v : β → Nat} {best : Keyed.Best}
    {branch : Keyed.Branch (width es) (Width.key (width es+1))}
    (write : Handoff.Produces a es tail U L)
    (lim : Ledger.Limited best branch R)
    (run : Dispatch.Computes f v best branch w (Width.proposal (width es+1)) R
      (tree es).nodes (Tape.file (tree es)).length P T) :
    let b := width es+1
    let k := Width.total b
    let j := Width.key b
    let D := (tree es).nodes
    let C := (Tape.file (tree es)).length
    let base := Session.peak es tail L (Dispatch.charge (width es) j R D C P)
    let out := Readout.answer best branch (Width.proposal b) q R (tree es)
    let g := step (Handoff.run a (Commit.handle (Dispatch.route f)))
    let z := State.probe (σ := σ) (β := β) tail.reverse (Readout.finish [] out)
    out.length = R+1 ∧
    ∃ i, i ≤ Session.time es tail U (Dispatch.delay j R C T) + extra b k j R ∧
      Span g (cells (Index.used (Handoff.cost a (Commit.bits v))))
        (peak base tail.length b k j R) (.play (Setup.input es tail) (word q) R) i z ∧
      g z = none := by
  intro b k j D C base out g z
  obtain ⟨n,le,r,fit⟩ := Session.execute a es tail write lim run
  let charge := Index.used (Handoff.cost a (Commit.bits v))
  have path := covered (charge := charge) (L := base) r (fun i s u => (fit i s u).2)
  obtain ⟨i,hi,tr,halt⟩ := append (k := k) _ charge best branch (Width.proposal b)
    (tree es) q tail.reverse (Setup.input es tail) lim path rfl
  rw [List.length_reverse] at tr
  exact ⟨(Readout.formatted best branch (Width.proposal b) q (tree es) lim).2.2,
    i,Nat.le_trans hi (Nat.add_le_add_right le _),tr,halt⟩

end URMBitRun.Graph.Respond

#print axioms URMBitRun.Graph.Respond.step
#print axioms URMBitRun.Graph.Respond.append
#print axioms URMBitRun.Graph.Respond.execute

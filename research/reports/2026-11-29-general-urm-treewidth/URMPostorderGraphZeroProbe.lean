import URMPostorderGraphMeters
import URMPostorderGraphRuler
import URMPostorderGraphRespond

/-!
The zero-key specialization takes only the graph packet and suffix.
Both the query and the padding clock are generated after the solve.
The theorem does not assume that the queried key occurs, or assert
that any particular matching semantics is encoded by zero.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.ZeroProbe
open Trial Script
open Respond (Client Phase desk)
variable {σ β : Type} {p w t n L U P T : Nat}

inductive State (σ β : Type) where
  | play (x : Meters.State (Client σ β))
  | measure (saved : Word) (file : Switch.Stack) (s : Ruler.State)
  | emit (saved : Word) (s : Readout.State)

def step (g : Phase σ β → Option (Phase σ β)) : State σ β → Option (State σ β)
  | .play x => match Meters.step g x with
    | some y => some (.play y)
    | none => match x.x with
      | .solve (r,c) => match (Handoff.expose c).data with
        | some (.ready u) =>
          some (.measure c.2.2.saved u.saved (Ruler.start c.2.2.slots x.d x.w r.bits))
        | _ => none
      | _ => none
  | .measure saved file s => match Ruler.step s with
    | some z => some (.measure saved file z)
    | none => match s with
      | .done q v => some (.emit saved (Readout.start file q v))
      | _ => none
  | .emit saved s => (Readout.step s).map (.emit saved)

def cells (charge : Client σ β → Nat) : State σ β → Nat
  | .play x => Meters.cells charge x + 2
  | .measure saved file s => saved.length + 3*file.length + Ruler.cells s + 2
  | .emit saved s => saved.length + Readout.cells s + 2

def extra (b d w : Nat) :=
  let j := Width.key b
  let v := Ruler.width b d w
  Ruler.time b d + 2 + Readout.time v j (Ledger.frame j v) (2^j)

def peak (L s b d w : Nat) :=
  let j := Width.key b
  let v := Ruler.width b d w
  let F := Ledger.frame j v
  max (L+d+w+2) (max (s+3*(F+1)+Ruler.space b d w+2) (s+Readout.space v j F 0+2))

theorem append (g : Phase σ β → Option (Phase σ β)) (charge : Client σ β → Nat)
    (best : Keyed.Best) (branch : Keyed.Branch t (Width.key (t+1))) (h : Nat)
    (d : Code p w t) (saved : Word) (x : Phase σ β)
    (lim : Ledger.Limited best branch (Ruler.width (t+1) d.nodes w))
    (run : Span (Meters.step g) (Meters.cells charge) (L+d.nodes+w)
      ⟨x,0,0⟩ n ⟨.solve (Trial.start 0 (Width.total (t+1)),
        desk σ β saved w t (table (Keyed.rules best branch) h d)),d.nodes,w⟩)
    (stop : g (.solve (Trial.start 0 (Width.total (t+1)),
        desk σ β saved w t (table (Keyed.rules best branch) h d))) = none) :
    let b := t+1
    let v := Ruler.width b d.nodes w
    let out := Readout.answer best branch h (Ruler.query b) v d
    let z := State.emit (σ := σ) (β := β) saved (Readout.finish [] out)
    out.length = v+1 ∧
    ∃ i, i ≤ n + extra b d.nodes w ∧
      Span (step g) (cells charge) (peak L saved.length b d.nodes w) (.play ⟨x,0,0⟩) i z ∧
      step g z = none := by
  intro b v out z
  let j := Width.key b
  let B := peak L saved.length b d.nodes w
  let root := table (Keyed.rules best branch) h d
  let file := Switch.stash root ++ []
  obtain ⟨rows,sz,len⟩ := Readout.formatted best branch h (Ruler.query b) d lim
  have fit : Switch.size root ≤ Ledger.frame j v := by
    unfold root
    rw [sz]
    exact Nat.mul_le_mul_right _ rows
  have size : file.length = Switch.size root+1 := by
    simp [file,Switch.stash,Switch.size]
  obtain ⟨m,le,r,_⟩ := Ruler.generate b d.nodes w (ones (Width.total b)) List.length_replicate
  obtain ⟨i,y,prep,li,s,endStep⟩ := Readout.root (σ := σ) (β := β)
    best branch h (Ruler.query b) v d saved
  change some (Readout.start file (word (Ruler.query b)) v) = some y at prep
  rw [← Option.some.inj prep] at s
  have first := run.lift (g := step g) (space := cells charge) (limit := B) State.play
    (by intro a ha; simp only [cells,B,peak]; omega)
    (by intro a u e; simp only [step,e])
  have middle := r.lift (g := step g) (space := cells charge) (limit := B)
    (State.measure saved file)
    (by
      intro a ha
      simp only [cells,B,peak]
      refine Nat.le_trans ?_ (Nat.le_max_right _ _)
      refine Nat.le_trans ?_ (Nat.le_max_left _ _)
      unfold j v at fit
      omega)
    (by intro a u e; simp only [step,e])
  have last := s.lift (g := step g) (space := cells charge) (limit := B)
    (State.emit saved)
    (by
      intro a ha
      change Readout.cells a ≤ Readout.space v j (Switch.size root) 0 at ha
      unfold j v at ha fit
      simp only [cells,B,peak,Readout.space] at ha ⊢
      refine Nat.le_trans ?_ (Nat.le_max_right _ _)
      refine Nat.le_trans ?_ (Nat.le_max_right _ _)
      omega)
    (by intro a u e; simp only [step,e,Option.map_some])
  have probes := middle.append (.next (middle.bound middle.run (Nat.le_refl _)) rfl last)
  have all := first.append (.next (first.bound first.run (Nat.le_refl _))
    (by simp only [step,Meters.step,stop,Option.map_none] <;> rfl) probes)
  refine ⟨len,_,?_,all,?_⟩
  · change i ≤ Readout.time v j (Switch.size root) root.length at li
    change root.length ≤ 2^j at rows
    unfold extra
    change _ ≤ n + (Ruler.time b d.nodes+2+Readout.time v j (Ledger.frame j v) (2^j))
    unfold Readout.time at li ⊢
    omega
  · simp only [z,out,step,endStep,Option.map_none]

/-- The only auxiliary inputs to the step function are the writer
and worker programs. Their specifications and the row width law
enter as proof hypotheses. -/
theorem execute (a : Handoff.Writer σ) (es : List (Row p w)) (tail : Word)
    {f : Dispatch.Worker β} {v : β → Nat} {best : Keyed.Best}
    {branch : Keyed.Branch (width es) (Width.key (width es+1))}
    (write : Handoff.Produces a es tail U L)
    (lim : Ledger.Limited best branch (Ruler.width (width es+1) (tree es).nodes w))
    (run : Dispatch.Computes f v best branch w (Width.proposal (width es+1))
      (Ruler.width (width es+1) (tree es).nodes w) (tree es).nodes
      (Tape.file (tree es)).length P T) :
    let b := width es+1
    let j := Width.key b
    let D := (tree es).nodes
    let C := (Tape.file (tree es)).length
    let R := Ruler.width b D w
    let base := Session.peak es tail L (Dispatch.charge (width es) j R D C P)
    let out := Readout.answer best branch (Width.proposal b) (Ruler.query b) R (tree es)
    let g := step (Handoff.run a (Commit.handle (Dispatch.route f)))
    let z := State.emit (σ := σ) (β := β) tail.reverse (Readout.finish [] out)
    out.length = R+1 ∧
    ∃ i, i ≤ Session.time es tail U (Dispatch.delay j R C T) + extra b D w ∧
      Span g (cells (Index.used (Handoff.cost a (Commit.bits v)))) (peak base tail.length b D w)
        (.play ⟨Setup.input es tail,0,0⟩) i z ∧ g z = none := by
  intro b j D C R base out g z
  obtain ⟨n,le,r,fit⟩ := Session.execute a es tail write lim run
  let call := Commit.handle (Dispatch.route f)
  let charge := Index.used (Handoff.cost a (Commit.bits v))
  have path := Meters.observe (B := base) a (Commit.bits v) call es tail write _ r
    (fun i s u => (fit i s u).2)
  obtain ⟨len,i,hi,tr,halt⟩ := append (L := base) (Handoff.run a call) charge
    best branch (Width.proposal b) (tree es) tail.reverse (Setup.input es tail) lim path rfl
  rw [List.length_reverse] at tr
  exact ⟨len,i,Nat.le_trans hi (Nat.add_le_add_right le _),tr,halt⟩

end URMBitRun.Graph.ZeroProbe

#print axioms URMBitRun.Graph.ZeroProbe.step
#print axioms URMBitRun.Graph.ZeroProbe.append
#print axioms URMBitRun.Graph.ZeroProbe.execute

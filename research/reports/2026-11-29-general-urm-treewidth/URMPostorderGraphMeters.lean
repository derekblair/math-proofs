import URMPostorderGraphService

/-!
Two unary observers for the solve. Count weight marks while the
packet reader is in its second field. Count a node exactly when a
borrow wraps off the trial word. Neither test reads a whole number.
The observers do not change the number or order of transitions.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Meters
open Trial Process
variable {α σ β : Type} {p w n k L U B : Nat}

structure State (α : Type) where
  x : Phase α
  d : Nat
  w : Nat

def mark (a : Packet.State) : Nat :=
  match a.pc,a.input with
  | .weight,true::_ => 1
  | _,_ => 0

def wrap (s : Trial.State) : Nat :=
  match s.pc,s.bits with
  | .borrow,[] => 1
  | _,_ => 0

def nodes : Phase α → Nat
  | .solve (a,_) => wrap a
  | _ => 0

def weight : Phase α → Nat
  | .input a => mark a
  | _ => 0

def step (f : Phase α → Option (Phase α)) (s : State α) : Option (State α) :=
  (f s.x).map fun y => ⟨y,s.d+nodes s.x,s.w+weight s.x⟩

def cells (v : α → Nat) (s : State α) := Process.space v s.x+s.d+s.w

private theorem count (a b : Packet.State) (e : Packet.step a = some b) :
    b.w = a.w + mark a := by
  unfold Packet.step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals first | contradiction | (subst b; simp [mark, *])

private theorem debit (a b : Trial.State) (e : Trial.step a = some b) :
    a.nodes = b.nodes + wrap a := by
  unfold Trial.step at e
  split at e <;> simp only [Option.some.injEq,reduceCtorEq] at e
  all_goals subst b; rfl

private theorem delta (f : Handler α) (x y : Trial.State × α) (e : drive f x = some y) :
    x.1.nodes = y.1.nodes + wrap x.1 := by
  obtain ⟨a,c⟩ := x
  simp only [drive] at e
  split at e
  · cases e
    rfl
  · cases h : Trial.step a with
    | none => simp [h] at e
    | some t =>
      simp only [h,Option.map_some,Option.some.injEq] at e
      subst y
      exact debit a t h

variable {f : Phase α → Option (Phase α)} {x y : State α}

private theorem forget (e : step f x = some y) :
    f x.x = some y.x ∧ x.d+x.w ≤ y.d+y.w := by
  unfold step at e
  cases q : f x.x with
  | none => simp [q] at e
  | some z =>
    simp only [q,Option.map_some,Option.some.injEq] at e
    subst y
    exact ⟨rfl,by dsimp; omega⟩

private theorem project (r : Run (step f) x n y) :
    Run f x.x n y.x ∧ x.d+x.w ≤ y.d+y.w := by
  induction r with
  | nil => exact ⟨.nil _,Nat.le_refl _⟩
  | next e _ ih =>
    obtain ⟨a,b⟩ := forget e
    exact ⟨.next a ih.1,Nat.le_trans b ih.2⟩

private theorem fit {v : α → Nat} (r : Run (step f) x n y)
    (bound : ∀ i s, Run f x.x i s → Process.space v s ≤ B) :
    Span (step f) (cells v) (B+y.d+y.w) x n y := by
  induction r with
  | nil =>
    have a := bound _ _ (.nil _)
    exact .stop (by unfold cells; omega)
  | next e r ih =>
    have a := bound _ _ (.nil _)
    have b := (project (.next e r)).2
    exact .next (by unfold cells; omega) e
      (ih (fun _ _ h => bound _ _ (.next (forget e).1 h)))

private theorem lift {γ : Type} {g : γ → Option γ} {s t : γ} (r : Run g s n t)
    (i : γ → State α) (e : ∀ a b, g a = some b → step f (i a) = some (i b)) :
    Run (step f) (i s) n (i t) := by
  induction r with
  | nil => exact .nil _
  | next a _ ih => exact .next (e _ _ a) ih

private theorem solve (call : Handler α)
    (link : ∀ a, f (.solve a) = (drive call a).map Phase.solve)
    {s t : Phase α} (r : Run f s n t) (w d : Nat) (a z : Trial.State × α)
    (hs : s = .solve a) (ht : t = .solve z) :
    ∃ i, d+a.1.nodes = i+z.1.nodes ∧ Run (step f) ⟨s,d,w⟩ n ⟨t,i,w⟩ := by
  induction r generalizing d a with
  | nil =>
    have eq := Phase.solve.inj (hs.symm.trans ht)
    subst a
    exact ⟨d,rfl,.nil _⟩
  | @next s u t n e r ih =>
    subst s
    have h := e
    rw [link] at h
    cases q : drive call a with
    | none => simp [q] at h
    | some b =>
      simp only [q,Option.map_some,Option.some.injEq] at h
      obtain ⟨i,hi,r'⟩ := ih (d+wrap a.1) b h.symm ht
      have := delta call a b q
      refine ⟨i,by omega,.next ?_ r'⟩
      simp only [step,e,Option.map_some]
      cases a; rfl

open Handoff
variable (a : Writer σ) (v : β → Nat) (call : Handler (Desk β))
  (es : List (Row p w)) (tail : Word)

include v in
/-- Reach the trial clock with no node marks spent and the original
weight width saved. This prefix is cancelled from the session trace. -/
private theorem launch (write : Produces a es tail U L) :
    ∃ i c, Run (step (Handoff.run a call)) ⟨Setup.input es tail,0,0⟩ i
      ⟨.solve (Trial.start (tree es).nodes (Width.total (width es+1)),c),0,w⟩ := by
  let g := Handoff.run a call
  let z := Index.init (.idle : Payload σ β)
  let make := Index.route (search (β := β) a)
  have stage (s : StoreOf σ β) : g (.setup s) =
      match Setup.prep (Clocks.step make) s with
      | some t => some (.setup t)
      | none => some (.solve s.2) := by
    cases eq : Setup.prep (Clocks.step make) s <;>
      unfold make at eq <;> simp only [g,Handoff.run,Setup.run,Process.step,eq]
  have packet := Packet.read p w es.length (Graph.payload es) tail (length_payload es)
  have first := lift (f := g) packet (fun s => ⟨.input s,0,s.w⟩) (by
    intro s t e
    have nd : s.pc ≠ .done := by intro h; simp [Packet.step,h] at e
    simp only [step,g,Handoff.run,Setup.run,Process.step,ite_eq_right nd,e,Option.map_some,
      nodes,weight,count s t e])
  have read := Setup.prepare (Clocks.bits (Index.cost (cost a v))) (Index.boot .idle)
    (Clocks.step make) es tail
  obtain ⟨_,_,indexed⟩ := Index.populate (search a) (cost a v) .idle es tail
  obtain ⟨_,_,plan⟩ := planning a v es tail write
  obtain ⟨_,_,emit⟩ := Clocks.produce make (Index.cost (cost a v)) es tail (tree es) z
  obtain ⟨_,_,clocks⟩ := Clocks.install make (Index.cost (cost a v)) es tail (tree es) z
  have setup := (((read.run.append indexed.run).append plan.run).append emit.run).append clocks.run
  have body := lift (f := g) setup (fun s => ⟨.setup s,0,w⟩) (by
    intro s t e
    simp only [step,stage,e,Option.map_some,nodes,weight,Nat.add_zero])
  have endStep : step g ⟨.setup (Clocks.terminal tail (tree es) z),0,w⟩ =
      some ⟨.solve (Trial.start (tree es).nodes (Width.total (width es+1)),
        Clocks.client tail (tree es) z),0,w⟩ := by
    have stop := Clocks.stop make tail (tree es) z
    simp only [step,stage,stop,Option.map_some,nodes,weight,Nat.add_zero] <;> rfl
  exact ⟨_,_,first.append (.next rfl (body.append (.one endStep)))⟩

theorem observe (write : Produces a es tail U L) (c : ClientOf σ β)
    (session : Run (Handoff.run a call) (Setup.input es tail) n (.solve (Trial.start 0 k,c)))
    (bound : ∀ i s, Run (Handoff.run a call) (Setup.input es tail) i s →
      Process.space (Index.used (cost a v)) s ≤ B) :
    Span (step (Handoff.run a call)) (cells (Index.used (cost a v))) (B+(tree es).nodes+w)
      ⟨Setup.input es tail,0,0⟩ n ⟨.solve (Trial.start 0 k,c),(tree es).nodes,w⟩ := by
  obtain ⟨i,z,head⟩ := launch a v call es tail write
  obtain ⟨le,rest⟩ := session.split rfl (project head).1
  obtain ⟨d,eq,tr⟩ := solve (f := Handoff.run a call) (Handoff.handler call) (fun _ => rfl) rest w 0
    (Trial.start (tree es).nodes (Width.total (width es+1)),z) (Trial.start 0 k,c) rfl rfl
  simp only [Trial.start,Nat.zero_add,Nat.add_zero] at eq
  subst d
  have all := head.append tr
  rw [Nat.add_sub_of_le le] at all
  exact fit all bound

end URMBitRun.Graph.Meters

#print axioms URMBitRun.Graph.Meters.step
#print axioms URMBitRun.Graph.Meters.observe

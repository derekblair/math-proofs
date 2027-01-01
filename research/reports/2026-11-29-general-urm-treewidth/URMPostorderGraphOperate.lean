import URMPostorderGraphUniform

/-!
Run an entire offer from the ready bank to the post-update bank.
At both ends the restored trial word, script and physical tables are
part of the equality. Macro costs are confined to the local rule and
the payload competition inside the splice.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Uniform
open Trial Width Script
variable {w t R C D : Nat} {e : Env t} {x : Table}
  {best : Keyed.Best} {g : Rule} {branch : Keyed.Branch t (key (t+1))}

def candidate (f : Keyed.Branch t (key (t+1))) (e : Env t) (u : Word) :=
  let b := t+1
  grid (key b) (proposal b) (args e).1 (args e).2.1 (f (e.1.headD .leaf)) (value u)

theorem offer (best : Keyed.Best) (g : Rule) (law : Implements g branch)
    (w : Nat) (e : Env t) (x : Table) (u : Word) (len : u.length = total (t+1))
    (o : Opcode.Op) (eq : Opcode.cmd t o = e.1.headD .leaf) :
    step best g (opened w e x u o) =
      some (applyRow u (Trial.Cursor.file w e.1) (t+1) (Commit.bank e x)
        (decide (value u = 0)) ((candidate branch e u).map splitRow)) := by
  let f := Fields.read (key (t+1)) (proposal (t+1)) u
  let a := Lookup.result (args e).1 (args e).2.1 f
  have hit : g (t+1) o (Lookup.output a.1) (Lookup.output a.2) f.proposal =
      (candidate branch e u).map splitRow := by
    rw [law,eq]
    exact congrArg (Option.map splitRow) (Lookup.grid_access _ _ _ _ _ u len)
  rw [← hit]
  rfl

def changeTable {j : Nat} (best : Keyed.Best) (x : Table) : Option (Keyed.Entry j) → Table
  | none => x
  | some z => Keyed.insert j best (Keyed.pack z) x

theorem effect (lim : Ledger.Limited best branch R) (e : Env t) (x : Table) (u : Word) :
    let c := candidate branch e u
    (Ledger.work best branch).add (key (t+1)) (proposal (t+1)) e (value u) x =
      changeTable best x c ∧
    ∀ z, c = some z → z.2.length = R := by
  intro c
  simp only [c,candidate,Ledger.work,Jobs.add,Jobs.proposal,jobs,Keyed.rules,grid,atRow]
  let H := 2^proposal (t+1)
  let M := 2^key (t+1) * H
  generalize (args e).1[value u / M]? = a
  generalize (args e).2.1[value u % M / H]? = b
  cases a with
  | none => exact ⟨rfl,by intro z h; contradiction⟩
  | some l =>
    cases b with
    | none => exact ⟨rfl,by intro z h; contradiction⟩
    | some r =>
      simp only [Option.bind_some]
      constructor
      · generalize branch (e.1.headD .leaf) l r (value u % M % H) = m
        cases m <;> rfl
      · exact fun z h => lim.offer _ _ _ _ z h

private theorem store (g : Rule) (lim : Ledger.Limited best branch R)
    (s : Ledger.Valid w (key (t+1)) R D C e x)
    (u : Word) (z : Bool) (c : Option (Keyed.Entry (key (t+1))))
    (size : ∀ y, c = some y → y.2.length = R) :
    ∃ n, n ≤ Splice.time (key (t+1)) R + 1 ∧
      Span (step best g) cost (u.length+space t R D C)
        (applyRow u (Trial.Cursor.file w e.1) (t+1) (Commit.bank e x) z (c.map splitRow)) n
        (u,Commit.post w e (changeTable best x c) z) := by
  let B := u.length+space t R D C
  have after (y : Table) (ok : Ledger.Packed (key (t+1)) R y) :
      cost (u,Commit.post w e y z) ≤ B := by
    have a := Nat.le_trans (Teller.capacity cells w e y z).2 (Teller.reserve {s with acc := ok})
    change u.length+Handoff.cells (Commit.bits cells) (Commit.post w e y z) ≤ B
    simp only [B,space]
    omega
  cases c with
  | none => exact ⟨0,Nat.zero_le _,.stop (after x s.acc)⟩
  | some y =>
    let v := Keyed.insert (key (t+1)) best (Keyed.pack y) x
    have endRoom := after v (Ledger.insert lim s.acc y (size y rfl))
    have a := Nat.le_trans (Teller.capacity cells w e [] z).1
      (Teller.reserve {s with acc := Ledger.vacant})
    obtain ⟨n,le,p,stop⟩ := Splice.pass lim s.acc y (size y rfl)
    have q := p.lift (g := step best g) (space := cost) (limit := B)
      (write u (Trial.Cursor.file w e.1) (t+1) (Commit.bank e []) z)
      (by
        intro y hy
        simp only [cost,Dispatch.cost,write,Handoff.cells,Commit.bits,cells,B,space,
          Commit.result] at a ⊢
        omega)
      (by intro q r h; simp only [step,Dispatch.step,worker,write,h])
    exact ⟨n+1,Nat.succ_le_succ le,q.append (.next
      (q.bound q.run (Nat.le_refl _)) rfl (.stop endRoom))⟩

theorem computes (lim : Ledger.Limited best branch R) (law : Implements g branch)
    (w D C : Nat) :
    Dispatch.Computes (worker best g) cells best branch w (proposal (t+1)) R D C
      (space t R D C) (time (t+1) R C) := by
  intro e x s live u len y
  obtain ⟨n,o,eq,le,a⟩ := prepare best g s live u len
  obtain ⟨same,sz⟩ := effect lim e x u
  obtain ⟨m,fee,b⟩ := store g lim s u (decide (value u = 0)) (candidate branch e u) sz
  unfold y
  rw [same]
  exact ⟨n+(m+1),by unfold time; omega,a.append (.next (a.bound a.run (Nat.le_refl _))
    (offer best g law w e x u len o eq) b)⟩

end URMBitRun.Graph.Uniform

#print axioms URMBitRun.Graph.Uniform.offer
#print axioms URMBitRun.Graph.Uniform.effect
#print axioms URMBitRun.Graph.Uniform.computes

import URMPostorderGraphTeller

/-!
Install the dummy operands once. Let a worker change the physical
word and the local desk until it reaches the post state. The worker
has no access to the suffix. This dispatch owns the return bit, the
cursor, and the passage to the next command. Exhausted scripts are
inert, so the service contract also covers unscheduled repetitions.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Dispatch
open Trial Script Commit Ledger
variable {σ : Type} {p w t j h R D C P T : Nat}
  {best : Keyed.Best} {branch : Keyed.Branch t j}

abbrev Port (σ : Type) := Word × DeskOf σ
abbrev Worker (σ : Type) := Port σ → Port σ

def dummyBank : Switch.State := ⟨.done,.zero,[none],[none],[],[]⟩

def route (f : Worker σ) : Handler (DeskOf σ) := fun z =>
  match z.2.data with
  | none => (false,z.1,⟨z.2.script,z.2.slots,some (.ready dummyBank)⟩)
  | some (.ready _) => match z.2.script with
    | [] => (true,z)
    | _::_ => (false,f z)
  | _ => (false,f z)

def step (f : Worker σ) (z : Port σ) : Option (Port σ) :=
  match z.2.data with
  | some (.worker _) => some (f z)
  | some (.ready _) => match z.2.script with
    | [] => none
    | _::_ => some (f z)
  | _ => none

def cost (v : σ → Nat) (z : Port σ) := z.1.length+Handoff.cells (bits v) z.2

/-- Local worker obligation, ending before any command is discarded. -/
def Computes (f : Worker σ) (v : σ → Nat) (best : Keyed.Best)
    (branch : Keyed.Branch t j) (w h R D C P T : Nat) :=
  ∀ e x, Valid w j R D C e x → e.1 ≠ [] → ∀ u : Word, u.length = j+(j+h) →
    let y := (work best branch).add j h e (value u) x
    ∃ n, n ≤ T ∧ Span (step f) (cost v) (u.length+P) (u,result w e x) n
      (u,post w e y (decide (value u = 0)))

def charge (t j R D C P : Nat) := max P (Teller.space t j R D C)
def delay (j R C T : Nat) := T+Teller.time j R C+1

/-- A fresh desk has no data. Once mounted every service return
leaves the complete canonical physical representation. -/
inductive Good (w t j R D C : Nat) : DeskOf σ → Prop where
  | fresh (cs : List (Cmd t)) :
    Valid w j R D C (cs,[]) [] → cs ≠ [] → Good w t j R D C ⟨Trial.Cursor.file w cs,t+1,none⟩
  | loaded (e : Env t) (x : Table) :
    Valid w j R D C e x → Good w t j R D C (result w e x)

def act (w h : Nat) (best : Keyed.Best) (branch : Keyed.Branch t j)
    (u : Word) (d : DeskOf σ) : DeskOf σ :=
  let s := Handoff.decode w t read d
  if s.1.1.isEmpty then d else
    let z := (work best branch).event j h (value u) s
    result w z.1 z.2

theorem mounted (d : Code p w t) (j R : Nat) :
    Good w t j R d.nodes (Tape.file d).length (Handoff.empty (β := Store σ) d) := by
  refine .fresh (emit d []) (Ledger.start d j R) ?_
  rw [← List.length_pos_iff,length_emit]
  cases d <;> simp [URMSeparator.Slots.Tree.nodes]

theorem fits (v : σ → Nat) (P : Nat) (d : DeskOf σ) (g : Good w t j R D C d) :
    Handoff.cells (bits v) d ≤ charge t j R D C P := by
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  cases g with
  | fresh cs s _ =>
    have q : (Trial.Cursor.file w cs).length ≤ C := s.tape
    change 2*(Trial.Cursor.file w cs).length+(t+1)+0 ≤ Teller.space t j R D C
    unfold Teller.space; omega
  | loaded e x s => exact Nat.le_trans (Teller.capacity v w e x false).1 (Teller.reserve s)

private theorem agree (f : Worker σ) (z y : Port σ) (eq : step f z = some y) :
    handle (route f) z = (false,y) := by
  obtain ⟨u,cs,b,a⟩ := z
  cases a with
  | none => contradiction
  | some a =>
    cases a with
    | worker => rw [← Option.some.inj eq]; rfl
    | ready =>
      cases cs with
      | nil => contradiction
      | cons => rw [← Option.some.inj eq]; rfl
    | post | flush => contradiction

private theorem prepend (f : Worker σ) (v : σ → Nat) {u a b : Port σ} {m n L : Nat}
    (r : Span (step f) (cost v) P u m a) (le : P ≤ L)
    (k : Call (handle (route f)) (Handoff.cells (bits v)) L a n b) :
    Call (handle (route f)) (Handoff.cells (bits v)) L u (m+n) b := by
  induction r with
  | stop => simpa only [Nat.zero_add] using k
  | @next z y a m bnd eq _ ih =>
    rw [Nat.succ_add]
    exact .more (Nat.le_trans bnd le) (agree f z y eq) (ih k)

variable {f : Worker σ} {v : σ → Nat}

theorem loaded (lim : Limited best branch R)
    (run : Computes f v best branch w h R D C P T) (u : Word) (len : u.length = j+(j+h))
    {e : Env t} {x : Table} (s : Valid w j R D C e x) :
    let d := result (σ := σ) w e x
    let z := act w h best branch u d
    Good w t j R D C z ∧ ∃ n, n ≤ T+Teller.time j R C ∧
      Call (handle (route f)) (Handoff.cells (bits v)) (u.length+charge t j R D C P)
        (u,d) n (u,z) := by
  dsimp only [act]
  rw [decoded e x s.safe s.code]
  by_cases live : e.1 = []
  · rw [ite_eq_left (by simp [live])]
    refine ⟨.loaded _ _ s,0,Nat.zero_le _,.ret
      (Nat.add_le_add_left (fits v P _ (.loaded _ _ s)) _) ?_⟩
    rw [result,live]; rfl
  · rw [ite_eq_right (by simp [live])]
    refine ⟨.loaded _ _ (advance s live lim h (value u)),?_⟩
    obtain ⟨n,le,a⟩ := run e x s live u len
    have updated : Valid w j R D C e ((work best branch).add j h e (value u) x) :=
      {s with acc := Ledger.update lim s.acc e h (value u)}
    obtain ⟨m,hm,b⟩ := Teller.deliver (route f) v u updated live (Nat.le_max_right P _)
    have k := prepend f v a (Nat.add_le_add_left (Nat.le_max_left P _) u.length) b
    refine ⟨n+m,by split at hm <;> omega,?_⟩
    unfold charge
    rw [Teller.finish] at k
    rw [Jobs.event]
    by_cases z : value u = 0
    · rw [ite_eq_left z] at k ⊢
      exact k
    · rw [ite_eq_right z] at k ⊢
      exact k

private theorem first (cs : List (Cmd t)) (ok : Close.Safe cs 0) :
    bank (cs,[]) [] = dummyBank := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases c with
    | leaf => rfl
    | one | join => simp [Close.Safe] at ok

theorem service (lim : Limited best branch R) (run : Computes f v best branch w h R D C P T) :
    Service (handle (route f)) (Handoff.cells (bits v)) (j+(j+h))
      (charge t j R D C P) (delay j R C T) (Good w t j R D C) (act w h best branch) := by
  constructor
  · exact fits v P
  · intro u len d g
    have pre := Nat.add_le_add_left (fits v P d g) u.length
    rw [← len]
    cases g with
    | loaded e x s =>
      obtain ⟨ok,n,le,r⟩ := loaded lim run u len s
      exact ⟨ok,n,by unfold delay; omega,r⟩
    | fresh cs s live =>
      let fresh : DeskOf σ := ⟨Trial.Cursor.file w cs,t+1,none⟩
      have eq : act w h best branch u fresh = act w h best branch u (result w (cs,[]) []) := by
        have r : Handoff.decode w t read fresh = ((cs,[]),[]) := by
          change ((Tape.view w t (Trial.Cursor.file w cs),[]),[]) = _
          rw [show Tape.view w t (Trial.Cursor.file w cs) = cs from s.code]
        rw [act,r,act,decoded _ _ s.safe s.code]
        simp [live]
      obtain ⟨ok,n,le,r⟩ := loaded lim run u len s
      rw [eq]
      refine ⟨ok,n+1,Nat.add_le_add_right le _,.more pre ?_ r⟩
      rw [result,first cs s.safe]
      rfl

end URMBitRun.Graph.Dispatch

#print axioms URMBitRun.Graph.Dispatch.route
#print axioms URMBitRun.Graph.Dispatch.mounted
#print axioms URMBitRun.Graph.Dispatch.fits
#print axioms URMBitRun.Graph.Dispatch.loaded
#print axioms URMBitRun.Graph.Dispatch.service

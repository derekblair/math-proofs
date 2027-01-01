import URMPostorderGraphTicket
import URMPostorderGraphCounters

/-!
One trial from the unary slot register and two operand frames.
Regenerate both key clocks and the proposal clock at every offer.
Return the slot marks in place and erase all three temporary clocks.
Neither width is a parameter of the transition.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Issue
open Trial Width

inductive Stage where
  | count (s : Counters.State) (l r : Lookup.Tape)
  | fetch (b : Nat) (s : Gate × OfferTicket.State)
  | release (b h j : Nat) (s : OfferTicket.State)

abbrev State := Word × Stage

def start (u : Word) (b : Nat) (l r : Lookup.Tape) : State :=
  (u,.count (Counters.start b) l r)

def finish (u : Word) (b : Nat) (xs ys : List Word) : State :=
  (u,.release b 0 0 (OfferTicket.answer xs ys (Fields.read (key b) (proposal b) u)))

def mount (l : Lookup.Tape) : Lookup.State := ⟨.seek,[],0,l,[],[],false⟩

def step : State → Option State
  | (u,.count s l r) => match Counters.step s with
    | some t => some (u,.count t l r)
    | none => some (u,.fetch s.slots (Gate.ready s.j s.h,.reading (mount l,mount r)))
  | (u,.fetch b s) =>
    let a := Gate.dispatch OfferTicket.work (u,s)
    if a.1 then match a.2.2.1 with
      | .pull h j _ _ _ _ _ => some (a.2.1,.release b h j a.2.2.2)
      | _ => none
    else some (a.2.1,.fetch b a.2.2)
  | (u,.release b (h+1) j s) => some (u,.release b h j s)
  | (u,.release b 0 (j+1) s) => some (u,.release b 0 j s)
  | _ => none

def cells : State → Nat
  | (u,.count s l r) => u.length + 2 + Counters.cells s + 2*(l.length+r.length)
  | (u,.fetch b s) => u.length + 2 + b + Gate.size OfferTicket.cells s
  | (u,.release b h j s) => u.length + 2 + b + h + 2*j + OfferTicket.cells s

def time (b F : Nat) :=
  Counters.time b + 2*total b + 3*key b + proposal b + 6 +
    2*((2*key b+3)*F+2*F+2)

def space (b F : Nat) := Counters.space b + 3*total b + 6*F + 15

variable {n K L : Nat}

private theorem drop (u : Word) (b h j : Nat) (s : OfferTicket.State)
    (room : u.length+2+b+h+2*j+OfferTicket.cells s ≤ L) :
    Span step cells L (u,.release b h j s) (h+j) (u,.release b 0 0 s) := by
  induction h with
  | zero =>
    rw [Nat.zero_add]
    induction j with
    | zero => exact .stop room
    | succ j ih => exact .next room rfl (ih (by omega))
  | succ h ih =>
    rw [Nat.succ_add]
    exact .next room rfl (ih (by omega))

private theorem fetch (b : Nat) {h j : Nat} {x : Word × Gate × OfferTicket.State}
    {u : Word} {s : OfferTicket.State}
    (r : Call (Gate.dispatch OfferTicket.work) (Gate.size OfferTicket.cells) K x n (u,Gate.ready j h,s))
    (bound : K+2+b ≤ L) (room : u.length+2+b+h+2*j+OfferTicket.cells s ≤ L) :
    Span step cells L (x.1,.fetch b x.2) (n+1+(h+j)) (u,.release b 0 0 s) := by
  generalize ht : (u,Gate.ready j h,s) = final at r
  induction r with
  | @ret w v y le e =>
    subst y
    rw [Nat.succ_add,Nat.zero_add]
    exact .next (by simp only [cells]; omega)
      (by simp only [step,e,ite_true,Gate.ready]) (drop u b h j s room)
  | @more w g t y m le e _ ih =>
    rw [show m.succ+1+(h+j) = m+1+(h+j)+1 by omega]
    exact .next (by simp only [cells]; omega) (by simp only [step,e,Bool.false_eq_true,ite_false]) (ih ht)

private theorem cost (xs : List Word) (j F : Nat) (ok : (Lookup.encode xs).length ≤ F) :
    Lookup.time xs j ≤ (2*j+3)*F+2*F+2 := by
  have le : xs.length ≤ (Lookup.encode xs).length := by
    clear ok
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      simp only [Lookup.encode,List.flatMap_cons,Lookup.frame,List.length_append,
        List.length_cons,List.length_nil] at *
      omega
  have := Nat.mul_le_mul_left (2*j+3) (Nat.le_trans le ok)
  unfold Lookup.time
  omega

theorem pass (u : Word) (b F : Nat) (xs ys : List Word) (len : u.length = total b)
    (l : (Lookup.encode xs).length ≤ F) (r : (Lookup.encode ys).length ≤ F) :
    ∃ n, n ≤ time b F ∧ Span step cells (space b F)
      (start u b (Lookup.encode xs) (Lookup.encode ys)) n (finish u b xs ys) := by
  obtain ⟨i,le,a⟩ := Counters.generate b
  obtain ⟨room,k,small,z⟩ := OfferTicket.call (key b) (proposal b) xs ys u len
  have x := a.lift (g := step) (space := cells) (limit := space b F)
    (fun s => (u,Stage.count s (Lookup.encode xs) (Lookup.encode ys)))
    (by intro s hs; simp only [cells,space]; omega)
    (by intro s t e; simp only [step,e])
  have y := fetch b z (L := space b F) (by
    simp only [space,Counters.space,total,Lookup.space]
    omega) (by
    simp only [space,Counters.space,total,Lookup.space] at room len ⊢
    omega)
  refine ⟨_,?_,x.append (.next (x.bound x.run (Nat.le_refl _)) rfl y)⟩
  have left := cost xs (key b) F l
  have right := cost ys (key b) F r
  unfold time total
  omega

end URMBitRun.Graph.Issue

#print axioms URMBitRun.Graph.Issue.step
#print axioms URMBitRun.Graph.Issue.pass

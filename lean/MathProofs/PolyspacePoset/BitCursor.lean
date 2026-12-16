import MathProofs.PolyspacePoset.OnlineExecution

/-! One-way lookup. The cursor sees only one bit at a time.
Its two input states request a tag bit or extend a unary tally.
A continuation has no access to the unread input. -/
namespace PolyspacePoset.Store

inductive BitCursor (α : Type)
  | stop (a : α)
  | bit (next : Option Bool → BitCursor α)
  | count (i : ℕ) (next : ℕ → BitCursor α)

variable {α β : Type}

def BitCursor.chain (f : α → BitCursor β) : BitCursor α → BitCursor β
  | .stop x => f x
  | .bit g => .bit (fun b => (g b).chain f)
  | .count i g => .count i (fun j => (g j).chain f)

instance : Monad BitCursor where
  pure := BitCursor.stop
  bind x f := x.chain f

def BitCursor.endValue : BitCursor α → α
  | .stop x => x
  | .bit f => (f none).endValue
  | .count i f => (f i).endValue

def BitCursor.feed (b : Bool) : BitCursor α → BitCursor α
  | .stop x => .stop x
  | .bit f => f (some b)
  | .count i f => if b then .count (i+1) f else f i

/-- Return the value, unused suffix and exact sequence of bit probes. -/
def BitCursor.scan : BitCursor α → Strip → α × Strip × Strip
  | r,[] => (r.endValue,[],[])
  | .stop x,b::t => (x,b::t,[])
  | r,b::t =>
    let z := (r.feed b).scan t
    (z.1,z.2.1,b::z.2.2)

def BitCursor.read (r : BitCursor α) (t : Strip) : α × Strip :=
  let z := r.scan t
  (z.1,z.2.1)

theorem BitCursor.probes (r : BitCursor α) (t : Strip) :
    (r.scan t).2.2 ++ (r.read t).2 = t := by
  unfold read
  induction t generalizing r with
  | nil => rfl
  | cons b t ih =>
    cases r with
    | stop x => rfl
    | bit f => exact congrArg (List.cons b) (ih ((BitCursor.bit f).feed b))
    | count i f => exact congrArg (List.cons b) (ih ((BitCursor.count i f).feed b))

theorem BitCursor.read_stop (x : α) (t : Strip) :
    (pure x : BitCursor α).read t = (x,t) := by cases t <;> rfl

theorem BitCursor.end_chain (r : BitCursor α) (f : α → BitCursor β) :
    (r.chain f).endValue = (f r.endValue).endValue := by
  induction r <;> simp [BitCursor.chain,BitCursor.endValue, *]

theorem BitCursor.read_bind (r : BitCursor α) (f : α → BitCursor β) (t : Strip) :
    (r >>= f).read t = (f (r.read t).1).read (r.read t).2 := by
  change (r.chain f).read t = _
  induction t generalizing r with
  | nil => simp only [read,scan,end_chain]
  | cons b t ih =>
    cases r with
    | stop x => rfl
    | bit g => exact ih (g (some b))
    | count i g =>
      cases b
      · exact ih (g i)
      · exact ih (.count (i+1) g)

def natCursor : BitCursor ℕ := .count 0 pure
def tagCursor : BitCursor (Option Bool) := .bit pure

theorem cursor_nat (t : Strip) : natCursor.read t = takeNat t := by
  suffices g : ∀ i, (BitCursor.count i pure).read t = (i+(takeNat t).1,(takeNat t).2) by
    simpa only [natCursor,Nat.zero_add] using g 0
  induction t with
  | nil => intro i; rfl
  | cons b t ih =>
    intro i
    cases b with
    | false => exact BitCursor.read_stop i t
    | true =>
      change (BitCursor.count (i+1) pure).read t = _
      rw [ih,takeNat]
      simp only [Nat.succ_add,Nat.add_succ]

theorem cursor_tag (b : Bool) (t : Strip) : tagCursor.read (b::t) = (some b,t) :=
  BitCursor.read_stop (some b) t

theorem cursor_nil : tagCursor.read [] = (none,[]) := rfl

end PolyspacePoset.Store

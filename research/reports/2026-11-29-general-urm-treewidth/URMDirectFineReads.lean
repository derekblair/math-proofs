import URMDirectFineSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
variable {α : Type} (f : Ports α)

def unread : State α → List Bool
  | .down xs _ _ _ | .up xs _ _ _ | .done xs _ _ _ | .scan _ xs _ _ _
  | .word _ xs _ _ _ _ | .pop _ xs _ _ _ _ => xs
  | .invalid => []

def Reads (xs ys : List Bool) (p : ℕ) : Prop :=
  ∃ a, xs = a ++ ys ∧ a.length ≤ 3 ∧ 2*a.length ≤ p

private theorem zero_bits (xs : List Bool) (p : ℕ) : Reads xs xs p :=
  ⟨[],rfl,by decide,Nat.zero_le _⟩

private theorem one_bit (a : Bool) (xs : List Bool) (p : ℕ) (h : 2 ≤ p) :
    Reads (a::xs) xs p := ⟨[a],rfl,by simp,h⟩

private theorem two_bits (a b : Bool) (xs : List Bool) (p : ℕ) (h : 4 ≤ p) :
    Reads (a::b::xs) xs p := ⟨[a,b],rfl,by simp,h⟩

private theorem three_bits (a b c : Bool) (xs : List Bool) (p : ℕ) (h : 6 ≤ p) :
    Reads (a::b::c::xs) xs p := ⟨[a,b,c],rfl,by simp,h⟩

/-- Charge each pop and move to its own successful transition.
Stack returns and clock reversals leave the input alone. -/
theorem read_move (v : State α) (ok : (move f v).2 ≠ .invalid) :
    Reads (unread v) (unread (move f v).2) (move f v).1 := by
  cases v with
  | invalid => exact zero_bits _ _
  | done => exact zero_bits _ _
  | down xs s c z =>
    match xs with
    | [] | [false] | [true] | [true,false] | false::false::_ | false::true::_ |
      true::false::_::_ | true::true::_ =>
      simp [move,unread] at ok ⊢ <;>
        first | exact two_bits _ _ _ _ (by decide) | exact three_bits _ _ _ _ _ (by decide)
  | up xs s c z =>
    match s with
    | [] | [false] | [true] | [true,true] | [true,true,true] | false::false::_ |
      false::true::_ | true::false::_ | true::true::false::_ | true::true::true::_::_ =>
      simp [move,unread] at ok ⊢ <;> exact zero_bits _ _
  | scan h xs s c z =>
    match xs with
    | [] | false::_ | true::_ =>
      cases h <;> simp [move,unread,nextTag] at ok ⊢ <;> exact one_bit _ _ _ (by decide)
  | word a xs s c d z =>
    cases c <;> cases xs <;> cases a <;> simp [move,unread] at ok ⊢ <;>
      first | exact zero_bits _ _ | exact one_bit _ _ _ (by decide)
  | pop h xs s c d z =>
    match s with
    | [] | [true] | false::_ | true::_::_ =>
      cases h <;> simp [move,unread,issue] at ok ⊢ <;> exact zero_bits _ _

theorem read_path {s u : State α} {p : ℕ} (h : Path f s p u) (ok : u ≠ .invalid) :
    s ≠ .invalid ∧ ∃ a, unread s = a ++ unread u ∧ 2*a.length ≤ p := by
  induction h with
  | refl => exact ⟨ok,[],rfl,le_rfl⟩
  | @cons v w y i j go _ ih =>
    obtain ⟨good,b,tail,paid⟩ := ih ok
    have step : (move f v).2 ≠ .invalid := by rw [go]; exact good
    have src : v ≠ .invalid := by intro e; subst v; exact step rfl
    have part := read_move f v step
    simp only [go] at part
    obtain ⟨a,head,_,cost⟩ := part
    refine ⟨src,a ++ b,?_,?_⟩
    · rw [head,tail,List.append_assoc]
    · rw [List.length_append,Nat.mul_add]
      exact Nat.add_le_add cost paid

/-- Split the same run, including pauses beyond its last move. -/
theorem split_pause {s u : State α} {p : ℕ} (h : Path f s p u)
    (stop : ∀ j, pause f j u = (u,0)) (i : ℕ) :
    let v := pause f i s
    Path f s v.2 v.1 ∧ ∃ q, Path f v.1 q u ∧ v.2+q = p := by
  induction h generalizing i with
  | refl =>
    rw [stop]
    exact ⟨.refl _,0,.refl _,rfl⟩
  | @cons v w y a b go tail ih =>
    cases i with
    | zero => exact ⟨.refl _,_,.cons go tail,zero_add _⟩
    | succ i =>
      obtain ⟨first,q,last,eq⟩ := ih stop i
      simp only [pause,go]
      exact ⟨.cons go first,q,last,by rw [add_assoc,eq]⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.read_move
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.read_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.split_pause

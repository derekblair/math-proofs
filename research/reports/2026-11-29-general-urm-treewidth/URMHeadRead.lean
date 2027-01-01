import URMSequentialSweep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing

/-- The nearest saved bit comes first. A short source produces
false at each missing port without pushing a fictitious bit. -/
structure Cursor where
  saved : List Bool
  src : List Bool

def contents (p : Cursor) := p.saved.reverse ++ p.src

def step : Cursor → Cursor
  | ⟨s,[]⟩ => ⟨s,[]⟩
  | ⟨s,x::xs⟩ => ⟨x::s,xs⟩

theorem step_spec (p : Cursor) :
    contents (step p) = contents p ∧ (step p).src = p.src.tail ∧
      (step p).saved.length ≤ p.saved.length+1 := by
  obtain ⟨s,src⟩ := p
  cases src <;> simp [step,contents,List.reverse_cons,List.append_assoc]

/-- A statically sized row of ports. At each bit the same read
drives the port and the push onto the return tape. -/
def draw : (d : ℕ) → Cursor → Bus d × Cursor
  | 0, p => (Fin.elim0,p)
  | d+1, p =>
    let a := draw d (step p)
    (Fin.cases (p.src.headD false) a.1,a.2)

theorem draw_spec (d : ℕ) (p : Cursor) :
    (draw d p).1 = (pull d p.src).value ∧ (draw d p).2.src = (pull d p.src).rest ∧
    contents (draw d p).2 = contents p ∧
    (draw d p).2.saved.length ≤ p.saved.length + d := by
  induction d generalizing p with
  | zero => exact ⟨rfl,rfl,rfl,le_rfl⟩
  | succ d ih =>
    obtain ⟨same,tail,space⟩ := step_spec p
    obtain ⟨bits,rest,inv,bound⟩ := ih (step p)
    rw [tail] at bits rest
    simp only [draw,pull,bits,rest,inv,same,true_and]
    <;> omega

/-- A fixed number of reverse moves. Only the totalized short
input case can run out of saved bits before the final move. -/
def rewind : ℕ → Cursor → Cursor
  | 0, p => p
  | _+1, ⟨[],xs⟩ => ⟨[],xs⟩
  | k+1, ⟨x::s,xs⟩ => rewind k ⟨s,x::xs⟩

theorem rewind_spec (k : ℕ) (p : Cursor) (h : p.saved.length ≤ k) :
    rewind k p = ⟨[],contents p⟩ := by
  obtain ⟨s,xs⟩ := p
  induction k generalizing s xs with
  | zero =>
    cases s with
    | nil => rfl
    | cons => simp at h
  | succ k ih =>
    cases s with
    | nil => rfl
    | cons x s =>
      rw [rewind,ih s (x::xs) (by simpa using h)]
      simp [contents,List.reverse_cons,List.append_assoc]

theorem read_home (d : ℕ) (xs : List Bool) :
    rewind d (draw d ⟨[],xs⟩).2 = ⟨[],xs⟩ := by
  obtain ⟨_,_,inv,space⟩ := draw_spec d ⟨[],xs⟩
  rw [rewind_spec d (draw d ⟨[],xs⟩).2 (by simpa using space),inv] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.step_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.draw_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.rewind_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.read_home

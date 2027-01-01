import URMRibbonSplit

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open HeadTape (Cursor draw sweepFrom switch)
open Memory.Frame (marks)
variable {α : Type} {n m d : ℕ}

structure Found (n m : ℕ) where
  value : Cell n m
  head : Cursor
  timer : List Bool
  rows : ℕ
  reads : ℕ

/-- A selector is popped before every row. Even after a hit the
controller renews the whole timer and visits every remaining row.
Neither audit counter is inspected. -/
def visit (p : Layout α d) (offer : α → Cell n m) :
    List Bool → List Bool → Cell n m → Bool → Cursor → ℕ → ℕ → Found n m
  | [], u, base, _, h, i, r => ⟨base,h,u,i,r⟩
  | b::bs, u, base, held, h, i, r =>
    let a := takeField u h
    let x := (fetch p a.bits).value
    let y := switch (b && !held) (offer x) base
    visit p offer bs a.timer y.value (held || b) a.head (i+1) (r+a.reads)

theorem visit_eq (p : Layout α d) (offer : α → Cell n m)
    (k : ℕ) (a : Bus k) (base : Cell n m) (held : Bool) (h : Cursor) (i r : ℕ) :
    visit p offer (List.ofFn a) (marks d) base held h i r =
      let z := sweepFrom p offer k a base held h
      Found.mk z.1 z.2 (marks d) (i+k) (r+k*d) := by
  induction k generalizing base held h i r with
  | zero => simp only [List.ofFn_zero,visit,sweepFrom,zero_mul,add_zero]
  | succ k ih =>
    simp only [List.ofFn_succ,visit,field_eq,decode,ih,sweepFrom]
    rw [Nat.succ_mul,show i+1+k = i+k.succ by omega,
      show r+d+k*d = r+(k*d+d) by omega]

def choose (p : Layout α d) (offer : α → Cell n m) (base : Cell n m)
    (timer selectors s : List Bool) : HeadTape.Pick n m × List Bool :=
  let y := visit p offer selectors timer base false ⟨[],s⟩ 0 0
  (⟨⟨⟨y.value,y.rows*muxPrice n m⟩,y.reads⟩,home y.head,
    HeadTape.sweepFee n m d y.rows⟩,y.timer)

theorem choose_eq (p : Layout α d) (offer : α → Cell n m) (base : Cell n m)
    (k : ℕ) (a : Bus k) (s : List Bool) :
    choose p offer base (marks d) (List.ofFn a) s =
      (HeadTape.pick p offer base k a s,marks d) := by
  obtain ⟨_,space⟩ := HeadTape.sweep_space p offer k a base false ⟨[],s⟩
  have back := HeadTape.rewind_spec (k*d)
    (sweepFrom p offer k a base false ⟨[],s⟩).2 (by simpa using space)
  simp only [choose,visit_eq,zero_add,HeadTape.pick,back,home_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.visit_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.choose_eq

import MathProofs.ATSPCore.Gates

/-! Compile gate derivations to a single Boolean instruction list shared
by all inputs. Each instruction prepends a bit to the register file.
Operand zero is hardwired false. Other local addresses count back from
the newest register. -/
namespace ATSPCore.Circuit
open scoped Classical

variable {I O X : Type}

inductive Pin (I : Type)
  | low
  | input (i : I)
  | localBit (offset : ℕ)

def Pin.valid (n : ℕ) : Pin I → Prop
  | .localBit i => i < n
  | _ => True

def Pin.get (x : I → Bool) (r : List Bool) : Pin I → Bool
  | .low => false
  | .input i => x i
  | .localBit i => r[i]?.getD false

def Pin.lift : Pin I → Pin I
  | .localBit i => .localBit (i+1)
  | p => p

lemma Pin.move {n : ℕ} {p : Pin I} (hp : p.valid n) :
    p.lift.valid (n+1) ∧ ∀ x r b, p.lift.get x (b::r) = p.get x r := by
  cases p <;> simp_all [Pin.lift,Pin.valid,Pin.get]

structure Instruction (I : Type) where
  a : Pin I
  b : Pin I
  table : Bool → Bool → Bool

def Instruction.run (i : Instruction I) (x : I → Bool) (r : List Bool) :=
  i.table (i.a.get x r) (i.b.get x r) :: r

/-- The tail runs first. No predecessor program is evaluated twice. -/
def execute (x : I → Bool) (ops : List (Instruction I)) :=
  ops.foldr (fun i r => i.run x r) []

def ordered : List (Instruction I) → Prop
  | [] => True
  | i::l => ordered l ∧ i.a.valid l.length ∧ i.b.valid l.length

lemma registers (x : I → Bool) (l : List (Instruction I)) :
    (execute x l).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa [execute,Instruction.run] using ih

structure Net (I O : Type) where
  ops : List (Instruction I)
  read : O → Pin I
  ok : ordered ops
  valid : ∀ o, (read o).valid ops.length

def Net.run (c : Net I O) (x : I → Bool) :=
  let r := execute x c.ops
  fun o => (c.read o).get x r

def present (l : List (Instruction I)) (x : X → I → Bool) (p : Wire X) :=
  ∃ s : Pin I, s.valid l.length ∧ ∀ z, s.get (x z) (execute (x z) l) = true ↔ p z

lemma present.push {l : List (Instruction I)} {x : X → I → Bool} {p : Wire X}
    (h : present l x p) (i : Instruction I) : present (i::l) x p := by
  obtain ⟨s,hv,e⟩ := h
  refine ⟨s.lift,(Pin.move hv).1,fun z => ?_⟩
  simp only [execute,List.foldr_cons,Instruction.run]
  rw [(Pin.move hv).2]
  exact e z

def given (x : X → I → Bool) : Bank X := Set.range fun i => fun z => x z i = true

theorem compile_gates (x : X → I → Bool) {G : Bank X} {k : ℕ}
    (h : Gates (given x) k G) :
    ∃ l : List (Instruction I), l.length = k ∧ ordered l ∧ ∀ p ∈ G, present l x p := by
  induction h with
  | start =>
    refine ⟨[],rfl,trivial,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨.input i,trivial,fun _ => Iff.rfl⟩
  | lit _ c ih =>
    obtain ⟨l,hl,ok,g⟩ := ih
    let i : Instruction I := ⟨.low,.low,fun _ _ => decide c⟩
    refine ⟨i::l,by simp [hl],⟨ok,trivial,trivial⟩,?_⟩
    rintro p (rfl|hp)
    · exact ⟨.localBit 0,Nat.zero_lt_succ _,by simp [execute,Instruction.run,Pin.get,i]⟩
    exact (g p hp).push i
  | gate _ a b f ih =>
    obtain ⟨l,hl,ok,g⟩ := ih
    obtain ⟨u,hu,eu⟩ := g _ a
    obtain ⟨v,hv,ev⟩ := g _ b
    let i : Instruction I := ⟨u,v,fun r s => decide (f (r = true) (s = true))⟩
    refine ⟨i::l,by simp [hl],⟨ok,hu,hv⟩,?_⟩
    rintro p (rfl|hp)
    · refine ⟨.localBit 0,Nat.zero_lt_succ _,fun z => ?_⟩
      change decide (f (u.get (x z) (execute (x z) l) = true)
        (v.get (x z) (execute (x z) l) = true)) = true ↔ _
      rw [decide_eq_true_eq,eu z,ev z]
    exact (g p hp).push i

theorem compile (x : X → I → Bool) (y : X → O → Prop) {k : ℕ}
    (h : Makes (given x) k (Set.range fun o => fun z => y z o)) :
    ∃ c : Net I O, c.ops.length ≤ k ∧ ∀ z o, c.run (x z) o = true ↔ y z o := by
  obtain ⟨t,le,_,d,sub⟩ := h
  obtain ⟨l,hl,ok,g⟩ := compile_gates x d
  have bits (o : O) := g _ (sub ⟨o,rfl⟩)
  unfold present at bits
  choose s hs e using bits
  exact ⟨⟨l,s,ok,hs⟩,hl.trans_le le,fun z o => e o z⟩

end ATSPCore.Circuit

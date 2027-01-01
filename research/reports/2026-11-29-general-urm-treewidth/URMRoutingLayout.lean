import URMRoutingBlock

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
/-- Concatenation and both projections have fixed wire positions.
The test in concatenate only depends on a wire number. -/
def concatenate {d e : ℕ} (x : Bus d) (y : Bus e) : Bus (d+e) := fun i =>
  if h : i.val < d then x ⟨i.val,h⟩ else y ⟨i.val-d,by omega⟩

def front (d e : ℕ) (z : Bus (d+e)) : Bus d :=
  fun i => z ⟨i.val,by omega⟩

def back (d e : ℕ) (z : Bus (d+e)) : Bus e :=
  fun i => z ⟨d+i.val,by omega⟩

variable {α β : Type} {d e : ℕ}

theorem front_concat (x : Bus d) (y : Bus e) :
    front d e (concatenate x y) = x := by
  funext i
  simp [front,concatenate,i.isLt]

theorem back_concat (x : Bus d) (y : Bus e) :
    back d e (concatenate x y) = y := by
  funext i
  have h : ¬ d + i.val < d := by omega
  simp [back,concatenate,h]

structure Layout (α : Type) (d : ℕ) where
  write : α → Bus d
  parse : Bus d → α
  recover : ∀ x, parse (write x) = x

def Layout.pair (p : Layout α d) (q : Layout β e) : Layout (α × β) (d+e) where
  write x := concatenate (p.write x.1) (q.write x.2)
  parse z := (p.parse (front d e z),q.parse (back d e z))
  recover x := by simp only [front_concat,back_concat,p.recover,q.recover,Prod.mk.eta]

def Layout.via (p : Layout α d) (out : β → α) (rebuild : α → β)
    (ok : ∀ x, rebuild (out x) = x) : Layout β d where
  write x := p.write (out x)
  parse z := rebuild (p.parse z)
  recover x := by rw [p.recover,ok]

def raw (d : ℕ) : Layout (Bus d) d := ⟨id,id,fun _ => rfl⟩
def flagBit : Layout Bool 1 := ⟨fun x _ => x,fun z => z 0,fun _ => rfl⟩

def spanBits (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => d + spanBits d k

theorem spanBits_eq (d k : ℕ) : spanBits d k = k*d := by
  induction k with
  | zero => simp [spanBits]
  | succ k ih => rw [spanBits,ih,Nat.succ_mul,add_comm]

def Layout.vector (p : Layout α d) : (k : ℕ) → Layout (Fin k → α) (spanBits d k)
  | 0 => ⟨fun _ => zero 0,fun _ => Fin.elim0,fun _ => funext fun i => Fin.elim0 i⟩
  | k+1 =>
    (p.pair (Layout.vector p k)).via (fun f : Fin (k+1) → α => (f 0,fun i => f i.succ))
      (fun x => Fin.cases x.1 x.2) (by
        intro f
        funext i
        cases i using Fin.cases <;> simp)

def socketLayout (n : ℕ) : Layout (Socket n) (2+(n+1)) :=
  ((flagBit.pair flagBit).pair (raw (n+1))).via
    (fun x : Socket n => ((x.required,x.allowed),x.weight))
    (fun z => ⟨z.1.1,z.1.2,z.2⟩) (fun _ => rfl)

def bankLayout (n m : ℕ) : Layout (Bank n m) (spanBits (2+(n+1)) m) :=
  (socketLayout n).vector m

def cellLayout (n m : ℕ) : Layout (Cell n m) (cellBits n m) :=
  (flagBit.pair ((raw (n+1)).pair (raw (width m)))).via
    (fun x : Cell n m => (x.live,x.data.objective,x.data.residue))
    (fun z => ⟨z.1,⟨z.2.1,z.2.2⟩⟩) (fun _ => rfl)

def pinBits (n m j : ℕ) := cellBits n m + (m+j)

def pinLayout (n m j : ℕ) : Layout (PinWord n m j) (pinBits n m j) :=
  ((cellLayout n m).pair ((raw m).pair (raw j))).via
    (fun x : PinWord n m j => (x.base,x.edges,x.regs))
    (fun z => ⟨z.1,z.2.1,z.2.2⟩) (fun _ => rfl)

def blockBits (n m j : ℕ) := 2 + (pinBits n m j + pinBits n m j)

def blockLayout (n m j : ℕ) : Layout (Block n m j) (blockBits n m j) :=
  ((flagBit.pair flagBit).pair ((pinLayout n m j).pair (pinLayout n m j))).via
    (fun x : Block n m j => ((x.skip,x.alt),x.left,x.right))
    (fun z => ⟨z.1.1,z.1.2,z.2.1,z.2.2⟩) (fun _ => rfl)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.front_concat
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.back_concat
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.spanBits_eq

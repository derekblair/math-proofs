import URMAssemblyStream

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
open Routing
structure Readout (α : Type) where
  value : α
  rest : List Bool
  reads : ℕ

/-- A left-to-right reader. Padding on short strings makes the reader
total. The prefix lemmas below supply every requested bit. -/
def pull : (d : ℕ) → List Bool → Readout (Bus d)
  | 0, s => ⟨Fin.elim0,s,0⟩
  | d+1, s =>
    let t := pull d s.tail
    ⟨Fin.cases (s.headD false) t.value,t.rest,t.reads+1⟩

theorem pull_spec (d : ℕ) (x : Bus d) (s : List Bool) :
    pull d (List.ofFn x ++ s) = ⟨x,s,d⟩ := by
  induction d with
  | zero =>
    have e : (Fin.elim0 : Bus 0) = x := funext fun i => Fin.elim0 i
    simp only [List.ofFn_zero,List.nil_append,pull,e]
  | succ d ih =>
    have e : (Fin.cases (x 0) (fun i => x i.succ) : Bus (d+1)) = x := by
      funext i
      cases i using Fin.cases <;> simp
    rw [List.ofFn_succ,List.cons_append,pull]
    simp only [List.tail_cons,ih]
    exact congrArg (fun y : Bus (d+1) => Readout.mk y s (d+1)) e

variable {α : Type} {d k : ℕ}

def fetch (p : Layout α d) (s : List Bool) : Readout α :=
  let t := pull d s
  ⟨p.parse t.value,t.rest,t.reads⟩

theorem fetch_bits (p : Layout α d) (x : Bus d) (s : List Bool) :
    fetch p (List.ofFn x ++ s) = ⟨p.parse x,s,d⟩ := by
  rw [fetch,pull_spec]

def record (p : Layout α d) (x : α) := List.ofFn (p.write x)

theorem fetch_record (p : Layout α d) (x : α) (s : List Bool) :
    fetch p (record p x ++ s) = ⟨x,s,d⟩ := by
  rw [record,fetch_bits,p.recover]

def frames (p : Layout α d) (xs : Fin k → α) := record (p.vector k) xs

theorem frames_cons (p : Layout α d) (xs : Fin (k+1) → α) :
    frames p xs = record p (xs 0) ++ frames p (fun i : Fin k => xs i.succ) := by
  exact Assembly.list_concat (p.write (xs 0))
    ((p.vector k).write (fun i : Fin k => xs i.succ))

theorem frames_push (p : Layout α d) (x : α) (xs : Fin k → α) :
    frames p (Fin.cases x xs : Fin (k+1) → α) = record p x ++ frames p xs := by
  simp only [frames_cons,Fin.cases_zero,Fin.cases_succ]

theorem frames_length (p : Layout α d) (xs : Fin k → α) :
    (frames p xs).length = k*d := by
  rw [frames,record,List.length_ofFn,spanBits_eq]

/-- Prepend a bit list, charging one write per cons and leaving the
previous stack untouched. -/
def emit (s : List Bool) : List Bool → List Bool × ℕ
  | [] => (s,0)
  | b::bs =>
    let t := emit s bs
    (b::t.1,t.2+1)

theorem emit_spec (s xs : List Bool) : emit s xs = (xs ++ s,xs.length) := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [emit,ih,List.cons_append,List.length_cons]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.pull_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.fetch_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.fetch_record
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.frames_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.frames_push
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.frames_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.emit_spec

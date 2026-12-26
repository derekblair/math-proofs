import URMAssemblyRef

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
/-- Jobs are local to one node. Products take their left operand
from an already compiled child, never from another expression tree. -/
inductive Job (V : Type) (m : ℕ) where
  | use (x : Source V m)
  | skip (e : Sym2 V) (c : Word m)
  | times (x : Source V m) (y : Job V m)

variable {V : Type} {n m c : ℕ} {s t : Book V n m}

def send (s : Book V n m) : Job V m → Book V n m × Source V m
  | .use x => (s,x)
  | .skip e r => (s.write (.skip e (loadValue n (0,r))),.reg s.length)
  | .times x y =>
    let a := send s y
    let k := a.1.length
    (a.1.write (.mul (link n k x) (link n k a.2)),.reg k)

/-- Scheduling other jobs first cannot invalidate any of the sources. -/
def Ready (s : Book V n m) (c : ℕ) (j : Job V m) (z : Term V m) : Prop :=
  ∀ t, Keeps s t →
    Keeps t (send t j).1 ∧ (send t j).1.length ≤ t.length + c ∧
      Holds (send t j).1 (send t j).2 z

theorem ready_use {x : Source V m} {z : Term V m} (h : Holds s x z) :
    Ready s c (.use x) z :=
  fun t g => ⟨Keeps.refl t,Nat.le_add_right _ _,g h⟩

theorem ready_skip (s : Book V n m) (e : Sym2 V) (r : Word m) :
    Ready s 1 (.skip e r) (.skip e r) := by
  intro t _
  exact ⟨write_keeps t (.skip e (loadValue n (0,r))),le_rfl,
    write_holds t (.skip e (loadValue n (0,r))) (.skip e r) (fun _ => rfl)⟩

theorem ready_times {x : Source V m} {y : Job V m} {a b : Term V m}
    (h : Holds s x a) (g : Ready s c y b) :
    Ready s (c+1) (.times x y) (.mul a b) := by
  intro t keep
  obtain ⟨more,len,hit⟩ := g t keep
  let u := (send t y).1
  let op : Op V n m u.length :=
    .mul (link n u.length x) (link n u.length (send t y).2)
  exact ⟨more.trans (write_keeps u op),Nat.succ_le_succ len,
    write_mul (more (keep h)) hit⟩

/-- Pointwise agreement in emission order. The two rows at a position
share a key by construction. Duplicate keys are allowed. -/
inductive Pairs {K A B : Type} (R : A → B → Prop) :
    List (K × A) → List (K × B) → Prop where
  | nil : Pairs (K := K) R [] []
  | cons (k : K) {x : A} {y : B} {xs : List (K × A)} {ys : List (K × B)}
      (head : R x y) (tail : Pairs R xs ys) :
      Pairs R ((k,x)::xs) ((k,y)::ys)

variable {K A B : Type} {R S : A → B → Prop} {xs us : List (K × A)} {ys vs : List (K × B)}

theorem Pairs.append (h : Pairs R xs ys) (g : Pairs R us vs) :
    Pairs R (xs ++ us) (ys ++ vs) := by
  induction h with
  | nil => exact g
  | cons k a _ ih => exact .cons k a ih

theorem Pairs.imp (h : Pairs R xs ys) (g : ∀ x y, R x y → S x y) : Pairs S xs ys := by
  induction h with
  | nil => exact .nil
  | cons k a _ ih => exact .cons k (g _ _ a) ih

abbrev Table (K V : Type) (m : ℕ) := List (K × Source V m)
abbrev Jobs (K V : Type) (m : ℕ) := List (K × Job V m)

theorem keep_table {us : Table K V m} {vs : Blocks K V m}
    (h : Keeps s t) (g : Pairs (Holds s) us vs) : Pairs (Holds t) us vs :=
  g.imp (fun _ _ a => h a)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.ready_use
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.ready_skip
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.ready_times
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.Pairs.append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.Pairs.imp
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.keep_table

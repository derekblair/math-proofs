import URMTableRawFixed

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
variable {α : Type} {d : ℕ}

/-- A fixed controller. A leaf can hold a continuation, so looking
at a branch never requires computing either of its row payloads. -/
inductive Panel (α : Type) : ℕ → Type where
  | stop : α → Panel α 0
  | test {k : ℕ} : Panel α k → Panel α k → Panel α (k+1)

/-- Only construction uses arithmetic on branch labels. -/
def build : (k : ℕ) → (ℕ → α) → Panel α k
  | 0, f => .stop (f 0)
  | k+1, f => .test (build k (fun i => f (0+2*i))) (build k (fun i => f (1+2*i)))

/-- Read one low bit per fork. Count only tests on the taken path. -/
def follow : {k : ℕ} → Panel α k → Bus k → α × ℕ
  | _, .stop a, _ => (a,0)
  | _, .test l r, x =>
    let z := if x 0 then follow r (fun i => x i.succ) else follow l (fun i => x i.succ)
    (z.1,z.2+1)

theorem follow_build (x : Bus d) (f : ℕ → α) :
    follow (build d f) x = (f (number d x),d) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    cases e : x 0 <;> simp only [build,follow,e,Bool.false_eq_true,if_false,if_true,if_pos (rfl : true = true),ih,number]
      <;> rfl

def grid (d : ℕ) (f : ℕ → ℕ → α) : Panel (Panel α d) d :=
  build d (fun i => build d (f i))

def selectPair (p : Panel (Panel α d) d) (x y : Bus d) : α × ℕ :=
  let a := follow p x
  let z := follow a.1 y
  (z.1,a.2+z.2)

theorem select_grid (f : ℕ → ℕ → α) (x y : Bus d) :
    selectPair (grid d f) x y = (f (number d x) (number d y),2*d) := by
  simp only [selectPair,grid,follow_build,two_mul]

theorem select_digits (f : ℕ → ℕ → α) {u v : ℕ} (hu : u < 2^d) (hv : v < 2^d) :
    selectPair (grid d f) (digits d u) (digits d v) = (f u v,2*d) := by
  rw [select_grid,number_digits _ _ hu,number_digits _ _ hv]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.follow_build
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.select_grid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.select_digits

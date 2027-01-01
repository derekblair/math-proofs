import MathProofs.DyadicRank.WalkRows

/-! Reverse a list of distinct arcs from the same source. Each
destination key receives the source ID at the head of its column. -/
namespace DyadicRank.MomentTwin
open Route
variable {n : ℕ}

abbrev Columns (n : ℕ) := Trie (List (Fin n))

def column (t : Columns n) (y : Fin n) := (fetch t y).1.getD []

def addSource (x y : Fin n) (t : Columns n) : Columns n × ℕ :=
  let a := fetch t y
  let b := write t y (x :: a.1.getD [])
  (b.1,a.2+b.2+(2*height n+3))

theorem read_addSource (x y z : Fin n) (t : Columns n) :
    column (addSource x y t).1 z = if z = y then x::column t z else column t z := by
  by_cases h : z = y <;> simp [addSource,column,h]

/-- One dictionary read and write, the target and source IDs, and
a constant charge for control and the new list cell. -/
def scatterRate (h : ℕ) := (h+1)+(h+1)+(2*h+3)

def scatter (x : Fin n) (t : Columns n) : List (Fin n) → Columns n × ℕ
  | [] => (t,0)
  | y::ys =>
    let a := scatter x t ys
    let b := addSource x y a.1
    (b.1,a.2+b.2)

theorem scatter_read (x : Fin n) (t : Columns n) {ys : List (Fin n)}
    (hy : ys.Nodup) (z : Fin n) :
    column (scatter x t ys).1 z = if z ∈ ys then x::column t z else column t z := by
  induction ys with
  | nil => simp [scatter]
  | cons y ys ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hy
    by_cases h : z = y
    · subst z
      simp [scatter,read_addSource,ih ht,hn]
    · simp [scatter,read_addSource,ih ht,h]

theorem scatter_cost (x : Fin n) (t : Columns n) (ys : List (Fin n)) :
    (scatter x t ys).2 = ys.length * scatterRate (height n) := by
  induction ys with
  | nil => simp [scatter]
  | cons y ys ih =>
    simp only [scatter,addSource,fetch_cost,write_cost,ih,List.length_cons,Nat.succ_mul,scatterRate]

end DyadicRank.MomentTwin

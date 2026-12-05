import Lean
namespace FlatSweep

def addEdge (v : Nat → Int) (u w : Nat) : Nat → Int :=
  fun i => if i=u then v u + v w else v i

def subEdge (v : Nat → Int) (u w : Nat) : Nat → Int :=
  fun i => if i=u then v u - v w else v i

theorem sub_add_edge (v : Nat → Int) (u w : Nat) (hn : u≠w) :
    subEdge (addEdge v u w) u w = v := by
  funext i
  by_cases hi : i=u
  · subst i
    have hwu : w≠u := Ne.symm hn
    simp [addEdge,subEdge,hwu]
  · simp [addEdge,subEdge,hi]

def forward : List (Nat×Nat) → (Nat→Int) → (Nat→Int)
  | [],v => v
  | e::es,v => forward es (addEdge v e.1 e.2)
def undo : List (Nat×Nat) → (Nat→Int) → (Nat→Int)
  | [],v => v
  | e::es,v => subEdge (undo es v) e.1 e.2

theorem reverse_sweep (es : List (Nat×Nat)) (v : Nat→Int)
    (h : ∀ e ∈ es,e.1≠e.2) : undo es (forward es v)=v := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih =>
    simp only [forward,undo]
    rw [ih (addEdge v e.1 e.2) (fun z hz => h z (by simp [hz]))]
    exact sub_add_edge v e.1 e.2 (h e (by simp))

theorem no_rising_skip (first later least : Nat) (h1 : least < first)
    (h2 : later ≤ least) : ¬first < later := by omega

theorem pivot_bit (a b : Int) (x : Bool) :
    ((if x then a else 0)+b=0) ↔
      ((x=false ∧ b=0) ∨ (x=true ∧ b= -a)) := by
  cases x <;> simp <;> omega

theorem hyperplane_meet (l r c : Int) :
    l+r+c=0 ↔ l= -(r+c) := by omega

#print axioms sub_add_edge
#print axioms reverse_sweep
#print axioms no_rising_skip
#print axioms pivot_bit
#print axioms hyperplane_meet
end FlatSweep

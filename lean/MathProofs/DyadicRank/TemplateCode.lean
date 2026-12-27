import MathProofs.DyadicRank.TemplateShape
import MathProofs.DyadicRank.TemplateBuffer

/-! Lower a shape to single instructions and non-nested loops.
Each loop owns the zero initializing its sum and the addition ending
each iteration. Input and scratch addresses stay symbolic. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Template
open Tape (Formula)
open Tape.Formula
variable {I J S : Type} {n p : ℕ}

inductive Op (I : Type) where
  | lit (s : ℕ) (z : ℤ)
  | load (s : ℕ) (i : I)
  | join (s : ℕ) (mul : Bool)

def resolve (f : I → J) : Op I → Op J
  | .lit s z => .lit s z
  | .load s i => .load s (f i)
  | .join s m => .join s m

def rowCode : Formula I → ℕ → List (Op I)
  | .lit z, s => [.lit s z]
  | .leaf i, s => [.lit s 1,.load s i]
  | .node m u v, s => rowCode u s ++ (rowCode v (s+1) ++ [.join s m])

inductive Block (p : ℕ) where
  | fixed (op : Op Bool)
  | loop (s : ℕ) (body : List (Op (Fin p)))

def lower : Shape p → ℕ → List (Block p)
  | .lit z, s => [.fixed (.lit s z)]
  | .endpoint b, s => [.fixed (.lit s 1),.fixed (.load s b)]
  | .scan u, s => [.loop s (rowCode u (s+1))]
  | .join m f g, s => lower f s ++ (lower g (s+1) ++ [.fixed (.join s m)])

def program (p : ℕ) := lower (shape p) 0

/-- A consumer of successive instructions. The recursive version
specifies the order required even for noncommuting state changes. -/
def visit (step : S → Op I → S) : Formula I → ℕ → S → S
  | .lit z, s, w => step w (.lit s z)
  | .leaf i, s, w => step (step w (.lit s 1)) (.load s i)
  | .node m a b, s, w => step (visit step b (s+1) (visit step a s w)) (.join s m)

theorem rowCode_eq (step : S → Op J → S) (f : I → J) (u : Formula I) (s : ℕ) (w : S) :
    (rowCode u s).foldl (fun v op => step v (resolve f op)) w =
      visit step (substRow f u) s w := by
  induction u generalizing s w with
  | lit | leaf => rfl
  | node m a b ha hb =>
    simp only [rowCode,List.foldl_append,ha,hb,substRow,visit,
      List.foldl_cons,List.foldl_nil,resolve]

abbrev InputId (n p : ℕ) := Role p × Fin n

def iteration (step : S → Op (InputId n p) → S) (s : ℕ) (body : List (Op (Fin p)))
    (w : S) (a : Fin n) : S :=
  let v := body.foldl (fun z op => step z (resolve (middle a) op)) w
  step v (.join s false)

def execute (step : S → Op (InputId n p) → S) (j : Parcel n) (w : S) : Block p → S
  | .fixed op => step w (resolve (endpoint j.1) op)
  | .loop s body => (readImages (iteration step s body) j.2 (step w (.lit s 0))).1

def stream (step : S → Op (InputId n p) → S) (code : List (Block p)) (j : Parcel n) (w : S) :=
  code.foldl (execute step j) w

theorem loop_eq (step : S → Op (InputId n p) → S) (u : Formula (Fin p))
    (xs : List (Fin n)) (s : ℕ) (w : S) :
    xs.reverse.foldl (iteration step s (rowCode u (s+1))) (step w (.lit s 0)) =
      visit step (collect (atVertex u) xs) s w := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons,List.foldl_append,ih,collect,visit]
    simp only [List.foldl_cons,List.foldl_nil,iteration,rowCode_eq,atVertex]

theorem lower_eq (step : S → Op (InputId n p) → S) (j : Job n)
    (f : Shape p) (s : ℕ) (w : S) :
    stream step (lower f s) (turn j) w = visit step (expandJob j f) s w := by
  unfold stream
  induction f generalizing s w with
  | lit | endpoint => rfl
  | scan u =>
    simp only [lower,List.foldl_cons,List.foldl_nil,execute,readImages_spec,turn,
      reversePush_list,loop_eq,expandJob]
  | join m f g hf hg =>
    simp only [lower,List.foldl_append,hf,hg,expandJob,visit,
      List.foldl_cons,List.foldl_nil,execute,resolve]

theorem program_eq (step : S → Op (InputId n p) → S) (j : Job n) (w : S) :
    stream step (program p) (turn j) w = visit step (build p j) 0 w := by
  rw [program,lower_eq,expand_shape]

end DyadicRank.Sieve.Pinned.Discovery.Template

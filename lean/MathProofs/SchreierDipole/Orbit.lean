import MathProofs.SchreierDipole.Spectrum

namespace SchreierDipole.One

universe u
variable {F : Type u} [AddCommGroup F] (p : Plane F)

def forward (c : ℕ) (t : F) : F :=
  match c with
  | 0 => t
  | 1 => p.X t + p.a
  | _+2 => p.Y t + p.b

def backward (c : ℕ) (t : F) : F :=
  match c with
  | 0 => t
  | 1 => p.X.symm (t - p.a)
  | _+2 => p.Y.symm (t - p.b)

def step (b : Bool) (c : ℕ) (t : F) : F :=
  if b then backward p c t else forward p c t

theorem step_rev (c : ℕ) (t : F) : forward p c (backward p c t) = t := by
  match c with
  | 0 => rfl
  | 1 => simp [forward,backward]
  | _+2 => simp [forward,backward]

def trace (b : Bool) (t : F) : List ℕ → List (Vertex F)
  | [] => []
  | c::l => (b,t)::trace (!b) (step p b c t) l

def endpoint (b : Bool) (t : F) : List ℕ → Vertex F
  | [] => (b,t)
  | c::l => endpoint (!b) (step p b c t) l

def edge (a b : Vertex F) : Prop :=
  (a.1 = false ∧ b.1 = true ∧ ∃ c, forward p c a.2 = b.2) ∨
    (b.1 = false ∧ a.1 = true ∧ ∃ c, forward p c b.2 = a.2)

theorem walk (b : Bool) (t : F) (l : List ℕ) :
    Walk (edge p) (b,t) (trace p b t l) (endpoint p b t l) := by
  induction l generalizing b t with
  | nil => exact .nil _
  | cons c l ih =>
    refine .cons ?_ (ih _ _)
    cases b
    · exact .inl ⟨rfl,rfl,c,rfl⟩
    · exact .inr ⟨rfl,rfl,c,step_rev p c t⟩

theorem length (b : Bool) (t : F) (l : List ℕ) : (trace p b t l).length = l.length := by
  induction l generalizing b t <;> simp [trace, *]

theorem commute_inv (X Y : AddAut F) (e : ∀ t, X (Y t) = Y (X t)) (a : F) :
    X (Y.symm a) = Y.symm (X a) := by
  apply Y.injective
  rw [← e,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

theorem xy (a : F) : p.X (p.Y.symm a) = p.Y.symm (p.X a) := commute_inv _ _ p.comm a
theorem yx (a : F) : p.X.symm (p.Y a) = p.Y (p.X.symm a) :=
  (commute_inv p.Y p.X (fun x => (p.comm x).symm) a).symm
theorem invs (a : F) : p.X.symm (p.Y.symm a) = p.Y.symm (p.X.symm a) :=
  commute_inv p.X.symm p.Y (yx p) a

def first : List ℕ := [2,0,1,0,1,2,0,1,0,2,1,0,2,1,2,1,0,2,1,0,1,0,2,1,0,2,1,2,0,1,2,1]
def second : List ℕ := [1,0,1,0,1,2,0,1,2,1,0,1,0,2,1,0,2,0,1,2,1,0,2,1,0,1,0,2,0,1,2,0]

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem closed (w : List ℕ) (hw : w = first ∨ w = second) (a : F) :
    endpoint p false a w = (false,a) := by
  rcases hw with rfl|rfl <;>
    simp only [first,second,endpoint,step,backward,forward,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq,true_and,map_add,map_sub,
      p.comm,xy,yx,invs,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply] <;> abel

end SchreierDipole.One

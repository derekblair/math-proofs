import Std
namespace VerticalBridge
def Possible {ι : Type} (even : (ι → Bool) → Prop)
    (d : ι → Bool × Bool) (x y : ι) :=
  ∃ b c : ι → Bool, even b ∧ even c ∧ b x = false ∧ c y = false ∧
    ∀ i, d i = (b i, c i)

theorem coordinate_decomposition {ι : Type} {even : (ι → Bool) → Prop}
    {d : ι → Bool × Bool} {x y : ι}
    (eb : even (fun i => (d i).1)) (ec : even (fun i => (d i).2)) :
    Possible even d x y ↔ (d x).1 = false ∧ (d y).2 = false := by
  constructor
  · rintro ⟨_, _, _, _, bx, cy, h⟩
    exact ⟨by rw [h x]; exact bx, by rw [h y]; exact cy⟩
  · rintro ⟨xb,yc⟩
    refine ⟨fun i => (d i).1, fun i => (d i).2, eb, ec, xb, yc, ?_⟩
    intro i
    exact (Prod.eta (d i)).symm

def high (x : Nat) := x / 2 % 2
def low (x : Nat) := x % 2
def g (x : Nat) := (high x + low x) % 2
def L (x : Nat) := ([0,2,1,3] : List Nat)[x]!
def R (x : Nat) := ([0,3,1,2] : List Nat)[x]!
def tau (x : Nat) := ([0,1,3,2] : List Nat)[x]!

theorem palette : (List.range 4).all (fun x =>
    low (L x) == high x && low (R x) == g x &&
    g (R x) == high x && g (L x) == g x &&
    tau (L x) == R x && tau (R x) == L x) = true := by decide

theorem all_four {s t : Bool × Bool → Prop}
    (s0 : s (false,true)) (s1 : s (true,true))
    (t0 : ∃ a, t (a,false)) (t1 : ∃ a, t (a,true))
    (a b : Bool) :
    ∃ u v : Bool × Bool, s u ∧ t v ∧ (u.1 ^^ v.1,u.2 ^^ v.2) = (a,b) := by
  rcases t0 with ⟨a0,h0⟩
  rcases t1 with ⟨a1,h1⟩
  cases b
  · refine ⟨(a ^^ a1,true),(a1,true),?_,h1,?_⟩
    · cases a <;> cases a1 <;> first | exact s0 | exact s1
    · cases a <;> cases a1 <;> rfl
  · refine ⟨(a ^^ a0,true),(a0,false),?_,h0,?_⟩
    · cases a <;> cases a0 <;> first | exact s0 | exact s1
    · cases a <;> cases a0 <;> rfl

#print axioms all_four
#print axioms coordinate_decomposition
#print axioms palette
end VerticalBridge

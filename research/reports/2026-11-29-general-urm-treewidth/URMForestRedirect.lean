import URMForestDelete

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {v m d : ℕ}

/-- Read the pre-update endpoints with the shared occurrence hit
array. Select the endpoint opposite the vertex being removed. -/
def otherEnd (p : Port m → Bus d) (hit : Bus m) (x : Bus d) : Output (Bus d) :=
  let a := readHit hit (fun i => p (i,false))
  let b := readHit hit (fun i => p (i,true))
  let c := equalWord a.value x
  let z := selectBus d c.value b.value a.value
  ⟨z.value,a.gates+b.gates+(c.gates+z.gates)⟩

theorem otherEnd_gates (p : Port m → Bus d) (hit : Bus m) (x : Bus d) :
    (otherEnd p hit x).gates = 2*(m*(3*d))+(2*d+1+3*d) := by
  simp only [otherEnd,readHit_gates,equalWord_gates,selectBus,two_mul]

def endWords (d : ℕ) (p : Fin m → Fin v × Fin v) (q : Port m) :=
  digits d (endpoint p q).val

theorem otherEnd_spec (p : Fin m → Fin v × Fin v) (hv : v < 2^d) (hm : m < 2^d)
    (a : Bus m) (i : Fin m) (x y : Fin v) (pair : p i = (x,y) ∨ p i = (y,x)) :
    (otherEnd (endWords d p) (clearNames a (nameCommand d (some i))).value.1
      (digits d x.val)).value = digits d y.val := by
  simp only [otherEnd,readHit_some hm a i,selectBus_spec]
  change (if (equalWord (digits d (p i).1.val) (digits d x.val)).value = true then
    digits d (p i).2.val else digits d (p i).1.val) = _
  simp only [equalName hv]
  rcases pair with h|h
  · simp [h]
  · rw [h]
    by_cases same : y = x <;> simp [same]

def redirect (onBit : Bool) (x y z : Bus d) : Output (Bus d) :=
  let c := equalWord z x
  let u := selectBus d (onBit && c.value) y z
  ⟨u.value,c.gates+1+u.gates⟩

theorem redirect_gates (onBit : Bool) (x y z : Bus d) :
    (redirect onBit x y z).gates = 2*d+2+3*d := by
  simp only [redirect,equalWord_gates,selectBus] <;> rfl

theorem redirect_off (x y z : Bus d) : (redirect false x y z).value = z := by
  simp [redirect,selectBus_spec]

theorem redirect_on (hv : v < 2^d) (x y z : Fin v) :
    (redirect true (digits d x.val) (digits d y.val) (digits d z.val)).value =
      digits d (squash x y z).val := by
  simp only [redirect,selectBus_spec,Bool.true_and,equalName hv,squash]
  by_cases h : z = x <;> simp [h]

structure Frame (v m d : ℕ) where
  vertices : Bus v
  edges : Bus m
  ends : Port m → Bus d

def frameOf (d : ℕ) (t : URMForestLift.Reduction.Tree (Fin m) (Fin v)) : Frame v m d :=
  ⟨maskBits t.vertices,maskBits t.edges,endWords d t.ends⟩

/-- Drive both deletions and update even the disabled occurrence
ports. An isolated deletion has no edge command, so it redirects none. -/
def editFrame (z : Frame v m d) (x i : Bool × Bus d) : Output (Frame v m d) :=
  let a := clearNames z.vertices x
  let h := clearNames z.edges i
  let y := otherEnd z.ends h.value.1 x.2
  let u := fun q => redirect i.1 x.2 y.value (z.ends q)
  ⟨⟨a.value.2,h.value.2,fun q => (u q).value⟩,
    a.gates+h.gates+y.gates + ∑ q, (u q).gates⟩

def editPrice (v m d : ℕ) :=
  (v+m)*(2*d+4) + (2*(m*(3*d))+(2*d+1+3*d)) + (m*2)*(2*d+2+3*d)

theorem editFrame_gates (z : Frame v m d) (x i : Bool × Bus d) :
    (editFrame z x i).gates = editPrice v m d := by
  simp only [editFrame,clearNames_gates,otherEnd_gates,redirect_gates,sum_const,card_univ,
    Port,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_id,
    editPrice,add_mul]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.otherEnd_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.otherEnd_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.redirect_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.redirect_off
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.redirect_on
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.editFrame_gates

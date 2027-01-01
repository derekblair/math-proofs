import URMDecisionMode

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

structure Out where
  left : Head
  right : Head
  temp : Head
  carry : Bool
  work : ℕ

/-- One observed pop on the left times the other pop. A short
right input is padded. The extra unit in a round dispatches the
latched operation. The work counter never controls the pass. -/
def feedBits (o : Mode) : List Bool → List Bool → Head → Head → Bool → Out
  | [], g, r, s, c => ⟨⟨[],g⟩,r,s,c,1⟩
  | b::bs, g, r, s, c =>
    let a := Spindle.popZero r
    let u := signal o b a.bit c
    let v := feedBits o bs (b::g) a.head (putBit u.1 s) u.2
    {v with work := 6+a.work+gates o+v.work}

def feed (o : Mode) (l r s : Head) (c : Bool) := feedBits o l.live l.free r s c

theorem feed_step (o : Mode) (l r s : Head) (c : Bool) :
    feed o l r s c =
      match getBit l with
      | none => Out.mk l r s c 1
      | some (b,h) =>
        let a := Spindle.popZero r
        let u := signal o b a.bit c
        let v := feed o h a.head (putBit u.1 s) u.2
        {v with work := 6+a.work+gates o+v.work} := by
  obtain ⟨xs,g⟩ := l
  cases xs <;> rfl

theorem feed_spec {d : ℕ} (o : Mode) (x y : Bus d) (c : Bool) (g h : List Bool) (s : Head) :
    let v := feed o ⟨List.ofFn x,g⟩ ⟨List.ofFn y,h⟩ s c
    let u := expected o x y c
    v.left = ⟨[],(List.ofFn x).reverse ++ g⟩ ∧
      v.right = ⟨[],(List.ofFn y).reverse ++ h⟩ ∧
      v.temp.live = u.1.reverse ++ s.live ∧ v.carry = u.2 ∧
      v.work = (9+gates o)*d+1 ∧ Spindle.cells v.temp ≤ Spindle.cells s+d := by
  induction d generalizing c g h s with
  | zero =>
    simp only [List.ofFn_zero,expected_zero,List.reverse_nil,List.nil_append,
      mul_zero,add_zero]
    exact ⟨rfl,rfl,rfl,rfl,rfl,le_rfl⟩
  | succ d ih =>
    let u := signal o (x 0) (y 0) c
    obtain ⟨l,r,a,b,p,k⟩ := ih (fun i => x i.succ) (fun i => y i.succ) u.2
      (x 0::g) (y 0::h) (putBit u.1 s)
    dsimp only [u] at l r a b p k
    simp only [List.ofFn_succ,expected_next,List.reverse_cons,List.append_assoc,
      List.singleton_append,Nat.mul_succ]
    rw [feed_step]
    simp only [getBit,Spindle.popZero]
    refine ⟨l,r,a,b,?_,k.trans ?_⟩
    · rw [p]
      omega
    · simp only [Spindle.cells,putBit,List.length_tail,List.length_cons]
      omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.feed_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.feed_spec

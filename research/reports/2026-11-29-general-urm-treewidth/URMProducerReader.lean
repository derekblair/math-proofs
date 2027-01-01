import URMProducerCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open KeyBits Sequential Template

variable {t k : ℕ}

def fitSlot (t i : ℕ) : Fin (t+1) := if h : i < t+1 then ⟨i,h⟩ else 0

theorem fit_slot (x : Fin (t+1)) : fitSlot t x.val = x := by
  rw [fitSlot,dif_pos x.isLt] <;> rfl

def outlineBits : Outline (t+1) k → List Bool
  | .leaf => [false,false]
  | .join l r => false::true::(outlineBits l ++ outlineBits r)
  | .add x c => true::false::false::tag x.val (outlineBits c)
  | .drop x c => true::false::true::tag x.val (outlineBits c)
  | .edge x y p c =>
    true::true::tag x.val (tag y.val (List.ofFn p.1 ++ (List.ofFn p.2 ++ outlineBits c)))

def height : Outline (t+1) k → ℕ
  | .leaf => 1
  | .join l r => max (height l) (height r) + 1
  | .add _ c | .drop _ c | .edge _ _ _ c => height c + 1

/-- Read an outline in preorder. Invalid indices and short reads use
total defaults. Correctness is only claimed for encoded outlines. -/
def readOutline (t k : ℕ) : ℕ → List Bool → Readout (Outline (t+1) k)
  | _d+1, false::false::s => ⟨.leaf,s,2⟩
  | d+1, false::true::s =>
    let a := readOutline t k d s
    let b := readOutline t k d a.rest
    ⟨.join a.value b.value,b.rest,a.reads+b.reads+2⟩
  | d+1, true::false::drop::s =>
    let x := readTag s
    let a := readOutline t k d x.rest
    let i := fitSlot t x.value
    ⟨if drop then .drop i a.value else .add i a.value,a.rest,x.reads+a.reads+3⟩
  | d+1, true::true::s =>
    let x := readTag s
    let y := readTag x.rest
    let p := Sequential.pull (k+1) y.rest
    let q := Sequential.pull (k+1) p.rest
    let a := readOutline t k d q.rest
    ⟨.edge (fitSlot t x.value) (fitSlot t y.value) (p.value,q.value) a.value,
      a.rest,x.reads+y.reads+p.reads+q.reads+a.reads+2⟩
  | _, s => ⟨.leaf,s,0⟩

theorem read_outline (o : Outline (t+1) k) (d : ℕ) (le : height o ≤ d) (tail : List Bool) :
    readOutline t k d (outlineBits o ++ tail) = ⟨o,tail,(outlineBits o).length⟩ := by
  revert d le tail
  induction o with
  | leaf =>
    intro d le tail
    cases d with
    | zero => simp [height] at le
    | succ d => rfl
  | add x c ih =>
    intro d le tail
    cases d with
    | zero => simp [height] at le
    | succ d =>
      have sub : height c ≤ d := Nat.le_of_succ_le_succ le
      simp only [outlineBits,List.cons_append,readOutline,read_tag,fit_slot,ih d sub,
        Bool.false_eq_true,if_false,tag_length,List.length_cons] <;> congr 1 <;> omega
  | drop x c ih =>
    intro d le tail
    cases d with
    | zero => simp [height] at le
    | succ d =>
      have sub : height c ≤ d := Nat.le_of_succ_le_succ le
      simp only [outlineBits,List.cons_append,readOutline,read_tag,fit_slot,ih d sub,
        if_true,tag_length,List.length_cons] <;> congr 1 <;> omega
  | edge x y p c ih =>
    intro d le tail
    cases d with
    | zero => simp [height] at le
    | succ d =>
      have sub : height c ≤ d := Nat.le_of_succ_le_succ le
      simp only [outlineBits,List.cons_append,readOutline,read_tag,fit_slot,List.append_assoc,
        pull_spec,ih d sub,tag_length,List.length_cons,List.length_append,List.length_ofFn,
        Prod.mk.eta]
      <;> congr 1 <;> omega
  | join l r il ir =>
    intro d le tail
    cases d with
    | zero => simp [height] at le
    | succ d =>
      have sub : max (height l) (height r) ≤ d := Nat.le_of_succ_le_succ le
      have hl := (le_max_left _ _).trans sub
      have hr := (le_max_right _ _).trans sub
      simp only [outlineBits,List.cons_append,List.append_assoc,readOutline,il d hl,ir d hr,
        List.length_cons,List.length_append] <;> congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.fit_slot
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.read_outline

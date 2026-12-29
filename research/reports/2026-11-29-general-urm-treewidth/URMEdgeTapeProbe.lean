import URMEdgeTapeEvents

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape
open Forest.Stream.Returns (Head)
open Forest.Stream.OperandTape (getWord getWord_eq getWord_shorter putWord putWord_eq vacate)
open KeyBits.Canon (checkField chain)
variable {w : ℕ}

structure Probe where
  source : Head
  scratch : Head
  hit : Output Bool
  paid : ℕ

/-- The fixed field register can drive the decoder in forward
order and the scratch writer in reverse order. Check every word,
even after a match. An empty source still pays a test. -/
def scan (w : ℕ) (key : Bus (w+1)) (x y : Head) (a : Output Bool) (p : ℕ) : Probe :=
  if h : x.live = [] then ⟨x,y,a,p+1⟩
  else
    let z := getWord (w+1) x.live x.free [] 0
    let e := Sequential.pull (w+1) z.bits
    let c := checkField (inferInstance : LinearOrder (Fin (w+1))) e.value key
    let t := putWord z.bits.reverse y 0
    scan w key z.pos t.1 ⟨c.value || a.value,a.gates+(c.gates+1)⟩
      (p+1+z.cost+e.reads+t.2)
termination_by x.live.length
decreasing_by
  obtain ⟨l,f⟩ := x
  cases l with
  | nil => exact (h rfl).elim
  | cons b l => exact Nat.lt_succ_of_le (getWord_shorter w l (b::f) [b] 2)

theorem scan_one (key e : Bus (w+1)) (s f l g : List Bool) (a : Output Bool) (p : ℕ) :
    let bs := List.ofFn e
    let c := checkField (inferInstance : LinearOrder (Fin (w+1))) e key
    scan w key ⟨bs.reverse ++ s,f⟩ ⟨l,g⟩ a p =
      scan w key ⟨s,bs ++ f⟩ ⟨bs ++ l,vacate bs.reverse g⟩
        ⟨c.value || a.value,a.gates+(c.gates+1)⟩ (p+1+5*bs.length) := by
  intro bs c
  have sz : bs.length = w+1 := List.length_ofFn
  have ne : bs.reverse ++ s ≠ [] := by
    intro eq
    have h := congrArg List.length eq
    simp only [List.length_append,List.length_reverse,sz,List.length_nil] at h
    omega
  have r := getWord_eq bs.reverse s f [] 0
  simp only [List.length_reverse,sz,List.reverse_reverse,List.append_nil,zero_add] at r
  have d := Sequential.pull_spec (w+1) e []
  rw [List.append_nil] at d
  rw [scan,dif_neg ne]
  simp only [r,putWord_eq,List.reverse_reverse,List.length_reverse,zero_add,sz]
  dsimp only [bs,c]
  simp only [d,List.length_ofFn]
  congr 1 <;> omega

theorem scan_prefix (key : Bus (w+1)) (es : List (Bus (w+1))) (s f l g : List Bool) (p : ℕ) :
    let bs := words es
    scan w key ⟨bs.reverse ++ s,f⟩ ⟨l,g⟩ ⟨false,0⟩ p =
      scan w key ⟨s,bs ++ f⟩ ⟨bs ++ l,vacate bs.reverse g⟩
        (Dense.present es key) (p+es.length+5*bs.length) := by
  induction es generalizing s with
  | nil => simp [words,vacate,Dense.present,chain]
  | cons e es ih =>
    have eq : words (e::es) = List.ofFn e ++ words es := by simp only [words,List.flatMap_cons]
    dsimp only
    rw [eq,List.reverse_append,List.append_assoc,ih,scan_one,
      Forest.Stream.OperandTape.vacate_append,List.length_append,List.length_cons]
    simp only [List.append_assoc,Dense.present,chain]
    rw [show p+es.length+5*(words es).length+1+5*(List.ofFn e).length =
      p+(es.length+1)+5*((List.ofFn e).length+(words es).length) by omega]

theorem scan_eq (key : Bus (w+1)) (es : List (Bus (w+1))) (g : List Bool) :
    let bs := words es
    scan w key (Motion.fresh bs.reverse) ⟨[],g⟩ ⟨false,0⟩ 0 =
      ⟨⟨[],bs⟩,⟨bs,vacate bs.reverse g⟩,Dense.present es key,es.length+5*bs.length+1⟩ := by
  have a := scan_prefix key es [] [] [] g 0
  simp only [List.append_nil,zero_add] at a
  dsimp only [Motion.fresh]
  rw [a,scan,dif_pos rfl]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.scan_one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.scan_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.scan_eq

import URMReverseBankPauses

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
open Dense
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (transfer)
variable {w n : ℕ}

/-- Read the extents of the five actual final heads, before
discarding them at the output port of build. -/
def retained (w n m g : ℕ) (ts : List (Bus (w+1))) (data edges : Head) :=
  let r := send (words ts) []
  let z := transfer data (Motion.fresh [])
  let a := fold w n m g (Motion.fresh r.1) z.dst edges (Motion.fresh []) (saved m g []) 0 0
  cells z.src + cells a.tags + cells a.data + cells a.edges + cells a.scratch

def total (T D E H : ℕ) := T+2*D+E+(if H = 0 then 0 else E)

theorem retained_eq (m g : ℕ) (xs : List (PairData (w+1) n))
    (es : List (Bus (w+1))) (f : List Bool) :
    retained w n m g (xs.map PairData.tag) ⟨fields xs,f⟩ (Motion.fresh (words es).reverse) =
      total (names xs).length (fields xs).length (words es).length xs.length+f.length := by
  have h : words (xs.map PairData.tag) = names xs := rfl
  have len : (spent xs es []).length = if xs.length = 0 then 0 else (words es).length := by
    cases xs <;> simp [spent]
  simp only [retained,send_eq,h,List.append_nil,flip_eq,fold_eq]
  simp only [cells,Motion.fresh,List.length_nil,List.length_append,List.length_reverse,len,total]
  omega

/-- Independent pauses in the two groups are allowed. Their
sum is bounded by the actual attained final size, even in the
zero-row case when no scratch is ever touched. -/
def Peak (w n m g H : ℕ) (ts : List (Bus (w+1))) (ds : List Bool)
    (es : List (Bus (w+1))) : Prop :=
  ∀ f,
    let z := retained w n m g ts ⟨ds,f⟩ (Motion.fresh (words es).reverse)
    let E := (words es).length
    z = total (H*(w+1)) (H*width n) E H+f.length ∧
      z ≤ room (w+1) n m g H + 2*E + f.length ∧
      ∀ i j, RowPause (words ts) ds f i → EdgePause es H j → i+j ≤ z

theorem peak (m g : ℕ) (xs : List (PairData (w+1) n)) (es : List (Bus (w+1))) :
    Peak w n m g xs.length (xs.map PairData.tag) (fields xs) es := by
  intro f z E
  have eq : z = total (names xs).length (fields xs).length E xs.length+f.length :=
    retained_eq m g xs es f
  obtain ⟨a,b⟩ := lengths xs
  rw [eq]
  refine ⟨by rw [a,b],?_,?_⟩
  · rw [a,b]
    unfold total room
    split <;> omega
  · intro i j x y
    have s : i ≤ (names xs).length+2*(fields xs).length+f.length := row_pause x
    have t : j ≤ E+(if xs.length = 0 then 0 else E) := edge_pause y
    unfold total
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.retained_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.peak

import HasseSystemOperands
import HasseSuccessorDivide
import HasseFlowComparison

/-! Once the two system tables have been written, the rest of the cell
can be priced arithmetically. The input records may have wrapped. Reading
them as unsigned words suffices because the original instruction sequence
sees the same bits and has a unique final store. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
local notation:max s "[" k " ↦ " v "]" => Function.update s k v

def readTable (n w : ℕ) (xs : List Bool) : Entries := fun d j =>
  (Stack.value ((xs.drop ((n*j+d)*(w+1))).take (w+1)) : ℤ)

private theorem slice {rs : List (List Bool)} {i W : ℕ} (hi : i < rs.length)
    (hw : ∀ x ∈ rs, x.length = W) :
    (rs.flatten.drop (i*W)).take W = rs[i] := by
  have hp := Records.prefix_length W (rs.take i) (fun x hx => hw x (List.mem_of_mem_take hx))
  rw [List.length_take,Nat.min_eq_left hi.le] at hp
  rw [Records.flat_split hi,List.drop_left' hp]
  have len := hw _ (List.getElem_mem hi)
  rw [← len]
  simp

theorem records_readTable (n w : ℕ) (A : Entries) :
    Det.records n w (readTable n w (Det.records n w A).flatten) = Det.records n w A := by
  unfold Det.records
  refine List.map_congr_left fun i hi => ?_
  have lt : i < (Det.records n w A).length := by
    rw [Det.length_records]
    exact List.mem_range.mp hi
  have part := slice lt (Det.records_width n w A)
  simp only [Det.records,List.getElem_map,List.getElem_range] at part
  simp only [readTable,Nat.div_add_mod,part]
  simpa only [enc_length] using enc_value (enc (w+1) (A (i%n) (i/n)))

/-- Reconstruct the operand signs from the two tables in their actual
row and column order. The second determinant supplies the numerator. -/
def afterTables (w i : ℕ) (s : Store Reg) :=
  let n := (s (work 40)).length
  let A := readTable n w (s (work 41))
  let B := readTable n w (s (work 42))
  finishTicks n w i + quotientTicks w
    (s[a ↦ enc (w+1) (Det.psum n B (n^n))][b ↦ enc (w+1) ((i+1 : ℤ)*Det.psum n A (n^n))])

theorem afterTables_prepared {z : Store Reg} {n w i : ℕ}
    (scratch : Scratch z w i) (pos : 0 < n) (A B : Entries) :
    afterTables w i (prepared z n w A B) =
      finishTicks n w i + quotientTicks w
        (z[a ↦ enc (w+1) (determinant n B)][b ↦ enc (w+1) ((i+1 : ℤ)*determinant n A)]) := by
  let A' := readTable n w (Det.records n w A).flatten
  let B' := readTable n w (Det.records n w B).flatten
  have same : prepared z n w A' B' = prepared z n w A B := by
    simp only [prepared,A',B',records_readTable]
  have run := finish_exact scratch pos A' B'
  rw [same] at run
  have final := run.same_end (finish_exact scratch pos A B)
  have size : (prepared z n w A B (work 40)).length = n := length_unary n
  simp only [afterTables,size,Det.psum_det]
  rw [← final] <;> rfl

end HasseCounting.Stack.SampleSweep.SystemTables

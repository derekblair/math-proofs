import URMJobSpace
import URMTableRawPrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
open Returns Linker Linker.Producer KeyBits.Canon
variable {b k w h n m : ℕ}

/-- Sum the charges of the actual local calls. Child buffers are
specified by assemble, as justified by march_prefix. -/
def treeWork : Script b w n m → Buffer w h n m → ℕ
  | .leaf us xs, buf => (gather buf us (xs.map (startTask h))).work
  | .one c us xs, buf =>
    let y := (assemble c buf).value
    treeWork c buf + (gather y.buf us (unary y.rows xs)).work
  | .two l r us xs, buf =>
    let a := (assemble l buf).value
    let z := (assemble r a.buf).value
    treeWork l buf + treeWork r a.buf +
      (gather z.buf us (binary (unpack (a.rows.map Prod.snd)) z.rows xs)).work

def factor (b w h n m : ℕ) := pairLimit b w h n m + 7

theorem local_bound {d : ℕ} (hd : d ≤ 3) (t : Tree b) (s : Buffer w h n m)
    (js : List (Linker.Task w h n m)) (ok : Within d js) :
    (gather s (rawInput m t) js).work ≤ factor b w h n m * 2^attemptBits b := by
  have a := work_le hd _ js (Frames.input_bounded m t) ok
  have len : (rawInput m t).length ≤ 2^attemptBits b := by
    rw [← raw_payloads,List.length_map]
    exact TableTape.Raw.raw_length m t
  have z := a.trans (Nat.mul_le_mul_right _ len)
  have pos : 0 < (2 : ℕ)^attemptBits b := by positivity
  simp only [gather_eq,factor,add_mul]
  rw [mul_comm (pairLimit b w h n m)]
  omega

theorem tree_bound (n m : ℕ) (o : Outline b k) (buf : Buffer ((k+1)+(k+1)) h n m) :
    treeWork (description n m o) buf ≤
      factor b ((k+1)+(k+1)) h n m * (nodes (description n m o) * 2^attemptBits b) := by
  induction o generalizing buf with
  | leaf =>
    simp only [description,treeWork,nodes,one_mul]
    exact local_bound (by decide : 1 ≤ 3) _ _ _ (literal_bound _ _)
  | add x c ih | drop x c ih | edge x _ _ c ih =>
    simp only [description,treeWork,nodes,add_mul,one_mul,mul_add]
    exact Nat.add_le_add (ih buf) (local_bound (by decide : 2 ≤ 3) _ _ _ (one_bound _ _))
  | join l r il ir =>
    simp only [description,treeWork,nodes,add_mul,one_mul,mul_add]
    exact Nat.add_le_add (Nat.add_le_add (il buf) (ir _))
      (local_bound (le_refl 3) _ _ _ (two_bound _ _ _))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.local_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.tree_bound

import MathProofs.DyadicRank.MomentPostTree

/-! The second visit gets just the free suffix. Reunite the head
and tail before sampling the saved fields. Two trips across the
row are additional to the return passes of stamp and sample. -/
noncomputable section
namespace DyadicRank.MomentPost
open MomentWire (Cells sample)
open MomentKey (Plan)
variable {n : ℕ}

structure Visit where
  row : Array ℕ
  tape : Cells
  moves : ℕ

def finish (k t b : ℕ) (x : Visit) (next : Cells → Visit) : Visit :=
  let saved := park (encode k t x.row) x.tape
  let y := next saved.1.2
  let tape := saved.1.1 ++ y.tape
  let read := sample (span k t) tape
  ⟨combine k t b read.1 y.row,tape,x.moves+y.moves+saved.2+read.2+2*span k t⟩

def visit (k t : ℕ) : Plan n → Cells → Visit
  | .tip _, s => ⟨Array.replicate (k+1) (min t 1),s,0⟩
  | .fork _ S l r, s => finish k t S.card (visit k t l s) (fun u => visit k t r u)

theorem finish_eq (k t b : ℕ) (x : Visit) (next : Cells → Visit)
    (h : span k t ≤ x.tape.length) :
    let a := encode k t x.row
    let y := next (x.tape.drop (span k t))
    finish k t b x next =
      ⟨combine k t b a y.row,a ++ y.tape,x.moves+y.moves+8*span k t⟩ := by
  have he := encode_size k t x.row
  have hs := park_eq (he.le.trans h)
  have hr := MomentWire.sample_image (encode k t x.row) (next (x.tape.drop (span k t))).tape
  rw [he] at hr
  simp only [finish,hs,he,hr]
  congr 1
  omega

end DyadicRank.MomentPost

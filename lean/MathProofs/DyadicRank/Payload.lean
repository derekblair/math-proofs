import MathProofs.DyadicRank.CandidateArray

/-! Keep the final projection rectangle in the same array format.
The rows indexed by the winners form its Gram submatrix, so extraction
of that submatrix needs no further access to the host. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Finset Sparse PrimeTable
variable {I : Type} [DecidableEq I] [Fintype I]

structure PanelData (I : Type) (W : ℕ) where
  ids : Array I
  data : Words (bits W)
  bill : Bill
  slots : ℕ

def rectangle (a : I → I → Arena.Sum) (s : Finset I) :=
  fetch (fun i (j : s) => a i j.val)

omit [DecidableEq I] in
theorem rectangle_total (a : I → I → Arena.Sum) (s : Finset I) (g : Arena.Sum → ℕ) :
    total g (rectangle a s) = box a g univ s := by
  rw [rectangle,total_eq,box]
  exact sum_congr rfl fun i _ => sum_attach s (fun j => g (a i j))

def finish (W : ℕ) (a : I → I → Arena.Sum) (z : Winners I) : PanelData I W :=
  let r := rectangle a (keys z.ids)
  let m := encode (bits W) r
  ⟨z.ids,m,⟨z.reads + total Arena.Sum.reads r,
    z.adder + total Arena.Sum.columns r,z.algebra⟩,z.slots+m.size⟩

def view {W : ℕ} (t : PanelData I W) : Run I :=
  ⟨keys t.ids,t.bill.reads,t.bill.adder,t.bill.algebra⟩

def extend (a : I → I → Arena.Sum) (t : Run I) : Run I :=
  ⟨t.ids,t.reads + box a Arena.Sum.reads univ t.ids,
    t.adder + box a Arena.Sum.columns univ t.ids,t.algebra⟩

theorem view_finish (W : ℕ) (a : I → I → Arena.Sum) (z : Winners I) :
    view (finish W a z) = extend a (forget z) := by
  simp only [view,finish,extend,forget,rectangle_total]

def run (ps : List ℕ) (W : ℕ) (a : I → I → Arena.Sum) (d : ℕ) (vs : List I) :=
  finish W a (choose ps W a d vs)

variable {W n : ℕ} {a : I → I → Arena.Sum}

theorem run_eq (h : Valid W a) (hn : Fintype.card I ≤ n) (d : ℕ) (vs : List I) :
    view (run (bank n W).1 W a d vs) = extend a (execute W a d vs) := by
  rw [run,view_finish,choose_eq h hn]

theorem run_slots (h : Valid W a) (ps : List ℕ) (d : ℕ) (vs : List I) :
    let t := run ps W a d vs
    t.slots ≤ 3*t.bill.reads := by
  let z := choose ps W a d vs
  have hc : z.slots ≤ 3*z.reads := choose_slots h ps d vs
  have ht := box_ge h univ (keys z.ids)
  rw [card_univ] at ht
  change (finish W a z).slots ≤ 3*(finish W a z).bill.reads
  simp only [finish,rectangle_total]
  rw [rectangle,fetch_size,Fintype.card_coe]
  omega

theorem payload (h : Valid W a) (ps : List ℕ) (d : ℕ) (vs : List I) :
    let t := run ps W a d vs
    matrix I (keys t.ids) t.data =
      Matrix.of fun i j => ((a i j.val).value : ℤ) := by
  exact matrix_eq (fun i (j : keys (choose ps W a d vs).ids) => a i j.val) _
    (fun i j => (Nat.lt_succ_of_le (h.small _ _)).trans_le (Nat.le_pow_clog (by decide) _))

end DyadicRank.Cache

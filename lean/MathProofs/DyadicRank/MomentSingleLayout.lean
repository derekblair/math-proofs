import MathProofs.DyadicRank.ProgramStorage
import MathProofs.DyadicRank.ProgramSweep
import MathProofs.DyadicRank.SegmentRecovery

/-! Reserve a single program of at most L instructions plus a stop record.
The register file has one input per coordinate and L+1 scratch slots.
The forward pass replaces the program in place with the reverse stack. -/
noncomputable section
namespace DyadicRank.MomentSingle
open Batch (bits)
open Sieve.Pinned Tape.Formula Tape.Ram
variable {n p L b : ℕ}

abbrev Expr (n p : ℕ) := Tape.Formula (Role p × Fin n)
abbrev Registers (n L p : ℕ) := File (Role p × Fin n) L
abbrev Bank (n L p b : ℕ) := Store (Registers n L p) b

def slots (n L p : ℕ) := (2+p)*n+(L+1)
def width (n L p : ℕ) := addrBits (Registers n L p)

theorem width_eq (n L p : ℕ) : width n L p = Nat.clog 2 (slots n L p) := by
  simp only [width,addrBits,Registers,File,Role,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,slots]

theorem peak_le_size {I : Type} (f : Tape.Formula I) : f.peak ≤ f.size := by
  induction f with
  | lit | leaf => exact Nat.zero_le _
  | node m a c ha hc =>
    rw [peak,size]
    exact max_le (ha.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _)))
      (Nat.succ_le_succ (hc.trans (Nat.le_add_left _ _)))

def start (n L p b : ℕ) : Bank n L p b × ℕ :=
  newStore (Registers n L p) b
    (⟨L+1,Batch.lt_two_pow (L+1)⟩ : Arena.Word (bits (L+1)))

def opening (L b a d : ℕ) := (L+1)*initRate b a d + (d+1)

theorem start_spec (n L p b : ℕ) :
    (start n L p b).1.size = L+1 ∧
      (start n L p b).2 = opening L b (width n L p) (bits (L+1)) :=
  newStore_spec (Registers n L p) b
    (⟨L+1,Batch.lt_two_pow (L+1)⟩ : Arena.Word (bits (L+1)))

def space (n L p b : ℕ) :=
  2*slots n L p*b + (L+1)*frameBits b (width n L p) + bits (L+1)

theorem space_eq {q : ℕ} {x v : Role p × Fin n → ZMod q}
    {s : Work (Role p × Fin n) L b} (hs : Ready (L+1) x v s) :
    (s.primal.size+s.adj.size)*b + s.mem.size*frameBits b (width n L p) + bits (L+1) =
      space n L p b := by
  obtain ⟨hp,ha,hm⟩ := hs.sizes
  have hc : s.primal.size = slots n L p := hp.trans (by
    simp only [slots,Role,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin])
  rw [ha,hc,hm,space,two_mul]

end DyadicRank.MomentSingle

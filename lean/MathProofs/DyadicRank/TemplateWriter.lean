import MathProofs.DyadicRank.TemplateCode
import MathProofs.DyadicRank.ProgramSweep

/-! A second consumer sends each instruction directly to the cursor
writer. Equality is on the entire writer, including the dirty suffix,
the position and the accumulated charge. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Template
open Tape (Formula)
open Tape.Formula Tape.Ram
open Arena (Word narrow)
variable {I : Type} [Fintype I] {n p b k L : ℕ}

def send (neg : Word b) (w : Writer (File I k) b L) : Op I → Writer (File I k) b L
  | .lit s z => writeOp neg (slot I k s) (.const z) w
  | .load s i =>
    let u := slot I k s
    writeOp neg u (.mul u (.inl i)) w
  | .join s m =>
    let u := slot I k s
    let v := slot I k (s+1)
    writeOp neg u (if m then .mul u v else .add u v) w

theorem visit_send (neg : Word b) (f : Formula I) (s : ℕ) (w : Writer (File I k) b L) :
    visit (send neg) f s w = generate neg k f s w := by
  induction f generalizing s w with
  | lit | leaf => rfl
  | node m a c ha hc => simp only [visit,ha,hc,send,generate]

def writeJob (neg : Word b) (L k : ℕ) (code : List (Block p)) (j : Parcel n)
    (m : Store (File (InputId n p) k) b) :=
  let w : Writer (File (InputId n p) k) b L := ⟨m,narrow L 0,0⟩
  sealProgram (stream (send neg) code j w)

theorem writeJob_eq (neg : Word b) (L k p : ℕ) (j : Job n)
    (m : Store (File (InputId n p) k) b) :
    writeJob neg L k (program p) (turn j) m = assemble neg L k (build p j) m := by
  dsimp only [writeJob,assemble]
  rw [program_eq,visit_send]

theorem writeJob_spec (neg : Word b) (L k p : ℕ) (j : Job n)
    (m : Store (File (InputId n p) k) b) (hc : (build p j).size < m.size)
    (hs : m.size < 2^L) :
    let z := writeJob neg L k (program p) (turn j) m
    z.1.size = m.size ∧ Loaded neg z.1 0 (emit k (build p j) 0) ∧
      z.2 = (build p j).size * writeRate b (addrBits (File (InputId n p) k)) L +
        framePort b (addrBits (File (InputId n p) k)) L := by
  rw [writeJob_eq]
  exact assemble_spec neg L k (build p j) m hc hs

def runJob (q L : ℕ) (neg : Word b) (code : List (Block p)) (j : Parcel n)
    (s : Work (InputId n p) k b) :=
  playLoaded q L s (writeJob neg L k code j s.mem)

theorem runJob_eq (q L : ℕ) (neg : Word b) (j : Job n) (s : Work (InputId n p) k b) :
    runJob q L neg (program p) (turn j) s = deliver q L neg (build p j) s := by
  rw [runJob,writeJob_eq,deliver]

end DyadicRank.Sieve.Pinned.Discovery.Template

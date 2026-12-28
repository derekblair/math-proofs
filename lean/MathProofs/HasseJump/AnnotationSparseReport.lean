import MathProofs.HasseJump.AnnotationSparseSplice

/-! # The local validity bit and the four finite report operations -/

namespace HasseJump.Clique.Verifier.Sparse
variable {K : Type}

abbrev Report (K : Type) := Store (Ports K) × Bool

def read (s : Report K) : Script.Report K := (decode id s.1,s.2 = true)

def pass [DecidableEq K] (s : Report K) := s.2 && (shut s.1 && acceptBit s.1)

theorem pass_iff [DecidableEq K] (s : Report K) :
    pass s = true ↔ Script.Pass (read s) := by
  rw [pass,Bool.and_eq_true,Bool.and_eq_true]
  exact and_congr Iff.rfl (and_congr (shut_iff _) (acceptBit_iff id _))

def blank (K : Type) [DecidableEq K] : Report K := (engine.start none,true)

theorem read_blank (K : Type) [DecidableEq K] :
    read (blank K) = Script.run .empty :=
  Prod.ext (engine_correct.empty (id : Ports K → Ports K)) (propext (by simp [read,blank,Script.run]))

variable [DecidableEq K]

def atom (i : Ports K) : Report K := (engine.start (some i),true)

theorem read_atom (i : Ports K) : read (atom i) = Script.run (.leaf i) :=
  Prod.ext (engine_correct.one id i) (propext (by simp [read,atom,Script.run]))

variable [Fintype K]

def step (f : K → K) (r : Panel K) (s : Report K) : Report K :=
  let u := engine.change (Script.rename f) (fun b i j => !b && r i.1 j.1) s.1
  (u,s.2 && room u)

theorem read_step (f : K → K) (r : Panel K) (s : Report K) :
    read (step f r s) = Script.step f (request r) (read s) := by
  have eq := engine_correct.change id id (Script.rename f)
    (fun b i j => !b && r i.1 j.1) (Script.rename f) (Script.add (request r))
    (fun _ => rfl) (by intro b i j; cases b <;> simp [Script.add,request]) s.1
  refine Prod.ext eq (propext ?_)
  simp only [step,read,Script.step,Bool.and_eq_true,room_iff,eq]

def combine (p q : Panel K) (s t : Report K) : Report K :=
  let u := connect p q s.1 t.1
  (u,s.2 && (t.2 && (guardBit p q s.1 t.1 && room u)))

theorem read_combine (p q : Panel K) (s t : Report K) :
    read (combine p q s t) = Script.combine (request p) (request q) (read s) (read t) := by
  refine Prod.ext (read_connect p q s.1 t.1) (propext ?_)
  simp only [combine,read,Script.combine,Bool.and_eq_true,guardBit_iff,room_iff,read_connect]

end HasseJump.Clique.Verifier.Sparse

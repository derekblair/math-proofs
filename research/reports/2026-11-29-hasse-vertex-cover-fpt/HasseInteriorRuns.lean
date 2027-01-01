import HasseConstantSpan
import HasseStreamWindows
import HassePairedFront

/-! Lossless run lists for a sequence of single steps and repeated
actions. A reported word can be looked up at any position of the
original program without assuming that the whole gap is constant. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Interior
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Runs := List (ℕ × ℕ)

def unpack (rs : Runs) := rs.flatMap fun r => List.replicate r.2 r.1

private def add (z n : ℕ) : Runs → Runs
  | [] => [(z,n)]
  | (w,m) :: rs => if z = w then (z,n+m) :: rs else (z,n) :: (w,m) :: rs

private theorem unpack_add (z n : ℕ) (rs : Runs) :
    unpack (add z n rs) = List.replicate n z ++ unpack rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    obtain ⟨w,m⟩ := r
    by_cases eq : z = w
    · subst w
      rw [add,ite_eq_left rfl]
      simp only [unpack,List.flatMap_cons,List.replicate_add,List.append_assoc]
    · rewrite [add,ite_eq_right eq]; rfl

private def singles : List ℕ → Runs → Runs
  | [],rs => rs
  | z :: zs,rs => add z 1 (singles zs rs)

private theorem unpack_singles (xs : List ℕ) (rs : Runs) :
    unpack (singles xs rs) = xs ++ unpack rs := by
  induction xs with
  | nil => rfl
  | cons z zs ih => rewrite [singles,unpack_add,ih]; rfl

def encode : List Strip → Runs
  | [] => []
  | .issued xs :: ps => singles xs (encode ps)
  | .repeated n z :: ps => add z n (encode ps)

theorem unpack_encode (ps : List Strip) : unpack (encode ps) = ps.flatMap Strip.words := by
  induction ps with
  | nil => rfl
  | cons s ps ih =>
    cases s with
    | issued xs => rw [encode,unpack_singles,ih,List.flatMap_cons,Strip.words]
    | repeated n z => rw [encode,unpack_add,ih,List.flatMap_cons,Strip.words]

variable {I : Input} {keep : ℕ → Bool} {p : Recorder I keep}

theorem at_step (a : Passage p) (j : ℕ) (hit : p.state.acc.steps+j < a.next.state.acc.steps) :
    (unpack (encode a.parts))[j]? = (allCodes I)[p.state.acc.steps+j]? := by
  rw [unpack_encode,a.at_step j hit,(capture_all I).1]

theorem compiled (a : Passage p) (depth j : ℕ)
    (hit : p.state.acc.steps+j < a.next.state.acc.steps) :
    ∃ x, inspectAt I depth (p.state.acc.steps+j) = some x ∧
      CompiledAt I (p.state.acc.steps+j) x ∧ (unpack (encode a.parts))[j]? = some x.code := by
  rw [unpack_encode]
  exact a.inspect depth j hit

/-- An independently started single-step check would see these exact
words. This does not charge a grouped traversal as individual work. -/
theorem individual (a : Passage p) (d e : ℕ) :
    Tandem.checkInterval I d e
      (fun i => ((unpack (encode a.parts))[i-p.state.acc.steps]?).getD 0)
      (p.state.acc.steps,a.next.state.acc.steps) = true := by
  rw [Tandem.check_interval]
  intro i lo hi
  have hit : p.state.acc.steps+(i-p.state.acc.steps) < a.next.state.acc.steps := by omega
  obtain ⟨x,_,_,code⟩ := compiled a d _ hit
  have eq := at_step a _ hit
  rw [Nat.add_sub_of_le lo] at eq
  rw [code] at eq
  rewrite [code,← eq]; rfl

end HasseCounting.Stack.SampleSweep.Segment.Witness.Interior

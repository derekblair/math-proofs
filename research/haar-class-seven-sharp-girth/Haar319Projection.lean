import Haar319Witness
import Haar319Decode

namespace Haar319Row

def project (m : Haar319.Mat) : Row :=
  #[m[0]!,m[1]!,m[2]!,m[3]!,m[4]!,m[5]!,m[6]!]

set_option maxRecDepth 80000
set_option maxHeartbeats 0

theorem stepMat_size (pos : Bool) (c : Fin 3) (m : Haar319.Mat) :
    (Haar319.stepMat pos c m).size = m.size := by
  by_cases h : c.val = 0
  · simp [Haar319.stepMat,h]
  · simp [Haar319.stepMat,h,Haar319.dim,List.range'_succ]

/-- The exact modular row projection of one packed triangular update. -/
theorem project_stepMat (pos : Bool) (c : Fin 3) (m : Haar319.Mat)
    (hm : m.size = 28) :
    project (Haar319.stepMat pos c m) = rowMove pos c.val (project m) := by
  have hc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
  rcases hc with h|h|h <;> cases pos <;>
    simp [Haar319.stepMat, rowMove, project, Haar319.dim, List.range'_succ,
      Haar319.weight, Haar319.idx, Haar319.P, modp, getElem!_def, ws, Haar319.yWeights, hm, h
    ]

def projectState (s : Haar319.State) : Bool × Row := (s.1, project s.2)
def rowStep (s : Bool × Row) (c : Nat) : Bool × Row :=
  (!s.1,rowMove s.1 c s.2)

theorem project_walk (s : Haar319.State) (hm : s.2.size = 28) (w : List (Fin 3)) :
    projectState (Haar319.walk s w) = (w.map Fin.val).foldl rowStep (projectState s) := by
  induction w generalizing s with
  | nil => rfl
  | cons c w ih =>
    have hs : (Haar319.step s c).2.size = 28 := by
      simpa [Haar319.step, stepMat_size] using hm
    have eq : projectState (Haar319.step s c) = rowStep (projectState s) c.val := by
      simp [projectState,Haar319.step,rowStep,project_stepMat _ _ _ hm]
    simpa only [Haar319.walk, List.foldl_cons, List.map_cons, ← eq] using
      ih (Haar319.step s c) hs

theorem project_endpoint (w : List (Fin 3)) :
    (projectState (Haar319.walk Haar319.start w)).2 = endpoint (w.map Fin.val) := by
  have h := project_walk Haar319.start (by decide) w
  exact congrArg Prod.snd h

/-- Reduction of all short half-word collisions in this packed matrix walk to
the single complete owner check. This theorem does not perform that check. -/
theorem packed_short_injective (shift whereAt : Nat → Nat)
    (h : check shift whereAt (List.range M) = true)
    (k : Nat) (hk : k ≤ 22) (a b : List (Fin 3))
    (al : a.length = k) (bl : b.length = k)
    (an : Haar319.nonbacktracking a = true) (bn : Haar319.nonbacktracking b = true)
    (e : Haar319.walk Haar319.start a = Haar319.walk Haar319.start b) : a = b := by
  apply Haar319.shorter_injective Haar319.step Haar319.start 22 k hk ?_ a b al bl an bn e
  intro A B Al Bl An Bn Eq
  apply decoded_key_injective shift whereAt h Al Bl An Bn
  rw [← project_endpoint A, ← project_endpoint B]
  exact congrArg (fun s => key (projectState s).2) Eq

#print axioms stepMat_size
#print axioms project_stepMat
#print axioms project_walk
#print axioms project_endpoint
#print axioms packed_short_injective

end Haar319Row

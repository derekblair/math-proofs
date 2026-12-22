import HasseActiveFrames

namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Reg Arith Routines CoMoMRecursiveEvaluator
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

noncomputable def inactiveCount (I : Input) := types (Exec.core I).length - 1

theorem rootDim (I : Input) (j : ℕ) :
    types (Points.order I j).length = inactiveCount I + 1 := by
  rw [show (Points.order I j).length = (Exec.core I).length from Points.pick_length I j]
  unfold inactiveCount types
  have : 0 < ((Exec.core I).length+1)*((Exec.core I).length+1) := by positivity
  omega

noncomputable def rootTarget (I : Input) (j : ℕ) : Alphabet (inactiveCount I + 1) → ℤ :=
  rootDim I j ▸ Points.roundP I j

theorem rootPacked (I : Input) (j : ℕ) :
    Child.packed (width I) _ (rootTarget I j) = Child.packed (width I) _ (Points.roundP I j) := by
  unfold rootTarget
  exact (show ∀ n m (h : n = m) (p : Alphabet n → ℤ),
    Child.packed (width I) m (h ▸ p) = Child.packed (width I) n p by
      intro n m h p; subst m; rfl) _ _ (rootDim I j) _

theorem rootReady (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) :
    ActiveReady (countedRoot I j t rest out) (width I) (rootTarget I j) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  rw [rootPacked]
  rfl

def releaseRoot : Flow Reg :=
  .seq (dropAll (work 0)) <| .seq (dropAll (work 4)) <| .seq (dropAll (work 10)) <|
    .seq (dropAll (work 11)) (dropAll point)

def releaseTime (W h t : ℕ) :=
  types h * W + 1 + ((2*h+2 + (2*h+2) + 1) + (2*h+2+1 + (types h-1+1 + (t+1))))

theorem release_runs (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) (y : ℤ) :
    let v := bank (context I j) (width I) (Reader.retained I).length rest out
    Runs releaseRoot ((countedRoot I j t rest out)[total ↦ enc (width I) y])
      (v[z ↦ enc (width I) t][total ↦ enc (width I) y])
      (releaseTime (width I) (Exec.core I).length t) := by
  let s := (countedRoot I j t rest out)[total ↦ enc (width I) y]
  let M := 2*(Exec.core I).length+2
  let xs := List.ofFn (fun _ : Fin M => (1 : ℕ))
  have a := dropAll_eq (A := work 0) (Child.packed (width I) _ (Points.roundP I j)) (s := s) rfl
  have b := dropAll_eq (A := work 4) (ulist xs) (s := s[work 0 ↦ List.nil]) rfl
  have d := dropAll_eq (A := work 10) (unary M)
    (s := s[work 0 ↦ List.nil][work 4 ↦ List.nil]) rfl
  have e := dropAll_eq (A := work 11) (unary (inactiveCount I))
    (s := s[work 0 ↦ List.nil][work 4 ↦ List.nil][work 10 ↦ List.nil]) rfl
  have f := dropAll_eq (A := point) (unary t)
    (s := s[work 0 ↦ List.nil][work 4 ↦ List.nil][work 10 ↦ List.nil][work 11 ↦ List.nil]) rfl
  refine (a.seq (b.seq (d.seq (e.seq f)))).congr ?_ ?_
  · funext x
    cases x with
    | work i =>
      by_cases h : i = 11
      · subst i; rfl
      by_cases k : i = 10
      · subst i; rfl
      by_cases l : i = 4
      · subst i; rfl
      by_cases m : i = 0
      · subst i; rfl
      simp [s,countedRoot,seededRoot,slotState,packedRoot,Function.update_apply,bank,h,k,l,m]
    | _ => rfl
  · have eq : xs = List.replicate M 1 := by
      exact (show ∀ n : ℕ, List.ofFn (fun _ : Fin n => (1 : ℕ)) = List.replicate n 1 by
        intro n; apply List.ext_getElem <;> simp) M
    rw [packed_length,show (Points.order I j).length = (Exec.core I).length from Points.pick_length I j,
      length_ulist,eq,List.sum_replicate,List.length_replicate,length_unary,length_unary,length_unary]
    simp [releaseTime,inactiveCount,M]

end HasseCounting.Stack.SampleSweep

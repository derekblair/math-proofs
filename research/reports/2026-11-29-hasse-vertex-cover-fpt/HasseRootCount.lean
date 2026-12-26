import HasseBankSweep

/-! The inactive dimension comes from the number of census entries,
including the zero counts. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Reg Arith Routines Odometer
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def rootCount : Flow Reg :=
  .seq (countAll counts (work 12) (work 13) (work 11))
    (.seq (transferAll (work 12) counts (work 13)) (drop (work 11)))

noncomputable def countedRoot (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) :=
  (seededRoot I j t rest out)[work 11 ↦ unary (types (Exec.core I).length - 1)]

theorem rootCount_runs (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) :
    Runs rootCount (seededRoot I j t rest out) (countedRoot I j t rest out)
      (4*I.n + 9*types (Exec.core I).length + 3) := by
  let s := seededRoot I j t rest out
  let xs := Loop.roundCensus I j
  have a := countAll_runs (A := counts) (B := work 12) (T := work 13) (H := work 11)
    (by decide) xs (s := s) rfl rfl
  rw [show s (work 12) = List.nil from rfl,show s (work 11) = List.nil from rfl,
    List.append_nil,List.append_nil] at a
  let u := s[counts ↦ List.nil][work 12 ↦ ulist xs.reverse][work 11 ↦ unary xs.length]
  have b := transferAll_runs (A := work 12) (B := counts) (T := work 13)
    (by decide) (by decide) (by decide) xs.reverse (s := u) rfl rfl
  have eq : u[work 12 ↦ []][counts ↦ ulist xs.reverse.reverse ++ u counts] =
      s[work 11 ↦ unary xs.length] := by
    funext x
    by_cases h : x = counts
    · subst x; simp [u,show s counts = ulist xs from rfl]
    by_cases k : x = work 12
    · subst x; rfl
    simp [u,Function.update_apply,h,k]
  rw [eq] at b
  have d := drop_runs (work 11) (s[work 11 ↦ unary xs.length])
  refine (a.seq (b.seq d)).congr ?_ ?_
  · simp [countedRoot,s,xs,Loop.length_roundCensus,unary,List.tail_replicate]
  · rw [sum_map_affine,sum_map_affine,List.sum_reverse,List.length_reverse]
    simp only [xs,Loop.sum_roundCensus,Loop.length_roundCensus]
    omega

theorem counted_ready (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) :
    SweepReady (2*(Exec.core I).length+2) (types (Exec.core I).length-1)
      (countedRoot I j t rest out) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro i hi _
  have hn (k : Fin 512) (hk : k.val < 12) : i ≠ k := by intro he; subst i; omega
  simp [countedRoot,seededRoot,slotState,packedRoot,bank,
    hn 11 (by decide),hn 10 (by decide),hn 9 (by decide),hn 8 (by decide),
    hn 7 (by decide),hn 6 (by decide),hn 5 (by decide),hn 4 (by decide),hn 0 (by decide)]

end HasseCounting.Stack.SampleSweep

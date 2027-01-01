import MathProofs.HasseJump.BagLeafManyDirectory
import MathProofs.HasseJump.BagLeafWeaveAdvance

/-! # Finite support for a simultaneous derivation -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
open Finset Guide Interior Interior.Weave Slack Discovery

variable {m n : ℕ} {c : Scan m n} {out : List (Target n)} {v x y : Label m n}

def Found (c : Scan m n) (out : List (Target n)) (v : Label m n) :=
  ∃ L, Listed L out ∧ ∀ M, L ⊆ M → v ∈ (Many.scan c M).keys

def Enables (c : Scan m n) (out : List (Target n)) (x y : Label m n) :=
  ∀ v, v.target ∈ out → Many.test c v x y = true → Found c out v

theorem start (c : Scan m n) (out : List (Target n)) :
    Enables c out Many.blank Many.blank := by
  intro v listed pass
  refine ⟨[v],fun u m => ?_,fun M sub => ?_⟩
  · rw [List.mem_singleton.mp m]; exact listed
  exact closed (Many.system c M) (fired (k := .stop)
    (List.mem_toFinset.mpr (sub List.mem_cons_self))
    (List.mem_filter.mpr ⟨List.mem_cons_self,pass⟩) rfl)

theorem Found.one (l : Found c out x) : Enables c out x Many.blank := by
  obtain ⟨L,ok,a⟩ := l
  intro v listed pass
  refine ⟨v :: L,fun u m => ?_,fun M sub => ?_⟩
  · rcases List.mem_cons.mp m with rfl | mem
    · exact listed
    exact ok _ mem
  have h := a M (fun _ m => sub (List.mem_cons_of_mem _ m))
  have i : x ∈ M := List.mem_toFinset.mp (contained (Many.system c M) _ h)
  exact closed (Many.system c M) (fired (k := .one x)
    (List.mem_toFinset.mpr (sub List.mem_cons_self))
    (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_,i,rfl⟩)),pass⟩) (decide_eq_true h))

theorem Found.two (l : Found c out x) (r : Found c out y) : Enables c out x y := by
  obtain ⟨L,ok,a⟩ := l
  obtain ⟨R,other,b⟩ := r
  intro v listed pass
  refine ⟨v :: (L ++ R),fun u m => ?_,fun M sub => ?_⟩
  · rcases List.mem_cons.mp m with rfl | mem
    · exact listed
    exact (List.mem_append.mp mem).elim (ok _) (other _)
  have h := a M (fun _ m => sub (List.mem_cons_of_mem _ (List.mem_append_left _ m)))
  have k := b M (fun _ m => sub (List.mem_cons_of_mem _ (List.mem_append_right _ m)))
  have i : x ∈ M := List.mem_toFinset.mp (contained (Many.system c M) _ h)
  have j : y ∈ M := List.mem_toFinset.mp (contained (Many.system c M) _ k)
  exact closed (Many.system c M) (fired (k := .two x y)
    (List.mem_toFinset.mpr (sub List.mem_cons_self))
    (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,i,List.mem_map.mpr ⟨_,j,rfl⟩⟩)),pass⟩)
    (decide_eq_true ⟨h,k⟩))

end HasseJump.Frontier.Detour.Leaf.Port.Many.Converse

import MathProofs.HasseJump.BagAtomTable

/-! # Minimum width using one local alphabet per boundary -/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Finset BagTree Transfer.Traversal

variable (P : Poset) (K : ℕ)

def searchAt (k : ℕ) : Tape := pick (shortBit P k) (table P K k (P.code.N+1))

def reject (k : ℕ) := !(shortBit P k (searchAt P K k))

def least := ((List.range (K+1)).filter (reject P K)).length

def bestTape : ℕ × Tape := (least P K,searchAt P K (least P K))

theorem passes {w k : ℕ} (bound : TreewidthLE (HasseAdj P.code.rel) w)
    (limit : w ≤ K) (le : k ≤ K) (room : min w (largest P K) ≤ k) :
    shortBit P k (searchAt P K k) = true := by
  classical
  obtain ⟨D⟩ := bound
  obtain ⟨a,ha⟩ := Frontier.complete _ w D
  obtain ⟨r,hr,bottom⟩ := Pairs.move ha limit
  have cap (C) (loc : Local P r C) : C.card ≤ k+1 := by
    have small : C.card ≤ w+1 := by
      rcases loc.2 with eq | ⟨p,sub⟩
      · simp [eq]
      exact (card_le_card sub).trans (hr.2.2.2.2.2 p)
    have few := loc.bound bottom
    omega
  obtain ⟨T,m,tape⟩ := present le hr cap bottom (P.code.N+1) _ _ (root P K r k) (by simp)
  refine pick_pass m ?_
  rw [shortBit,Bool.and_eq_true,decide_eq_true_eq,within_iff]
  exact ⟨by simpa using tape.length,T,rfl,by simpa using tape.full,tape.small⟩

theorem width_le (limit : treewidth (HasseAdj P.code.rel) ≤ K) :
    treewidth (HasseAdj P.code.rel) ≤ largest P K := by
  let w := treewidth (HasseAdj P.code.rel)
  let k := min w (largest P K)
  have ok := passes P K (treewidth_attained (HasseAdj P.code.rel)) limit
    (show k ≤ K from (min_le_left _ _).trans limit) le_rfl
  exact ((treewidth_le_iff P k).mpr ⟨_,ok⟩).trans (min_le_right _ _)

theorem searchAt_iff (k : ℕ) (le : k ≤ K) :
    shortBit P k (searchAt P K k) = true ↔ treewidth (HasseAdj P.code.rel) ≤ k := by
  refine ⟨fun ok => (treewidth_le_iff P k).mpr ⟨_,ok⟩,fun bound => ?_⟩
  exact passes P K ((shortBit_iff P k).mp ((treewidth_le_iff P k).mp bound)) le le
    (min_le_left _ _)

theorem least_eq : least P K = min (K+1) (treewidth (HasseAdj P.code.rel)) := by
  have cuts : (Finset.range (K+1)).filter (fun k => reject P K k = true) =
      Finset.range (min (K+1) (treewidth (HasseAdj P.code.rel))) := by
    ext k
    rw [mem_filter,mem_range,mem_range,lt_min_iff]
    by_cases hk : k < K+1
    · rw [reject,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,searchAt_iff P K k (by omega),not_le]
    · simp [hk]
  rw [least,← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
    List.toFinset_filter,List.toFinset_range,cuts,Finset.card_range]

theorem enabled_iff : least P K ≤ K ↔ treewidth (HasseAdj P.code.rel) ≤ K := by
  rw [least_eq]
  omega

theorem bestTape_spec (bound : treewidth (HasseAdj P.code.rel) ≤ K) :
    let a := bestTape P K
    a.1 = treewidth (HasseAdj P.code.rel) ∧ a.2.length = 2*P.code.N+1 ∧
      width a.2 = a.1 ∧ ∃ T : BagTree (Fin P.code.N),
        readFin P.code.N a.2 = some T ∧ BagTree.Valid (HasseAdj P.code.rel) T a.1 := by
  let a := bestTape P K
  have eq : a.1 = treewidth (HasseAdj P.code.rel) :=
    (least_eq P K).trans (min_eq_right (by omega))
  have ok : shortBit P a.1 a.2 = true := (searchAt_iff P K a.1 (eq.le.trans bound)).mpr eq.ge
  rw [shortBit,Bool.and_eq_true,decide_eq_true_eq,within_iff] at ok
  obtain ⟨len,T,code,valid⟩ := ok
  have le : width a.2 ≤ a.1 := by rw [code,BagTree.width_le]; exact valid.small
  have valid' : BagTree.Valid (HasseAdj P.code.rel) T (width a.2) :=
    ⟨valid.full,(BagTree.width_le Fin.val T _).mp (congrArg width code).ge⟩
  have lo : a.1 ≤ width a.2 := eq.le.trans
    (Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.code.rel) t}) valid'.treewidth)
  exact ⟨eq,len,le_antisymm le lo,T,(readFin_iff _ T).mpr code,valid⟩

def joint : Solution := (jumpResult P,guess P.code,bestTape P K)

theorem joint_spec (bound : treewidth (HasseAdj P.code.rel) ≤ K) :
    let s := joint P K
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      s.2.2.2.length = 2*P.code.N+1 := by
  obtain ⟨eq,len,measured,T,read,valid⟩ := bestTape_spec P K bound
  have hi := (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have ok : solutionBit P (joint P K) = true := by
    rw [solutionBit,Bool.and_eq_true,reportBit_iff]
    exact ⟨jumpResult_checked P,⟨measured,T,(readFin_iff _ T).mp read,valid⟩,
      ⟨(guess_spec P).1.trans eq.ge,eq.le.trans hi,len.le⟩,rfl⟩
  refine ⟨?_,rfl,rfl,eq,len⟩
  rw [verdict_eq,ok]
  have same : (joint P K).1.1 = (solution P).1.1 := rfl
  rw [decide_eq_true same] <;> rfl

end HasseJump.Frontier.Exact.Atoms

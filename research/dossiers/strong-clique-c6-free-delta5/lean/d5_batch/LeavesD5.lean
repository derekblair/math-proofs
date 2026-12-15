/-
  `LeavesD5.lean`: Assembles the 180 leaves (`leavesD5List`) across `r0 = 5..10`
  covering all 59 open `(n, r0)` cells in `casesD5C6` (`Δ = 5, T = 16, C6Free`),
  proves parameter validity (`leavesD5List_valid_params`) and full witness coverage
  (`leavesD5List_covered`) with zero kernel `decide` over clause formulas.
-/

import BridgeD5
import CutsD5_r5
import CutsD5_r6
import CutsD5_r7
import CutsD5_r8
import CutsD5_r9
import CutsD5_r10

namespace Erdos149

def leavesD5List : List LeafD5 :=
  leavesD5_r5 ++ leavesD5_r6 ++ leavesD5_r7 ++ leavesD5_r8 ++ leavesD5_r9 ++ leavesD5_r10

theorem leavesD5List_length : leavesD5List.length = 180 := by
  simp only [leavesD5List, List.length_append,
    leavesD5_r5_length, leavesD5_r6_length, leavesD5_r7_length,
    leavesD5_r8_length, leavesD5_r9_length, leavesD5_r10_length]

def checkLeafParam (p : LeafD5) : Bool :=
  decide (2 ≤ p.r0 ∧ p.r0 ≤ p.n) &&
  match p.mode with
  | LeafMode.unsplit _ => true
  | LeafMode.light k11 k10 k01 _ => decide (k11 + k10 + k01 = p.r0 - 2)
  | LeafMode.r10Light => decide (p.r0 = 10)

lemma checkLeafParam_sound {p : LeafD5} (h : checkLeafParam p = true) :
    2 ≤ p.r0 ∧ p.r0 ≤ p.n ∧ ValidLeafMode p.r0 5 p.mode := by
  cases hm : p.mode with
  | unsplit useT2a =>
    simp [checkLeafParam, hm, ValidLeafMode] at h ⊢
    exact h
  | light k11 k10 k01 useT2a =>
    simp [checkLeafParam, hm, ValidLeafMode] at h ⊢
    exact ⟨h.1.1, h.1.2, h.2⟩
  | r10Light =>
    simp [checkLeafParam, hm, ValidLeafMode] at h ⊢
    exact ⟨h.1.1, h.1.2, h.2⟩

private theorem r5_params_ok : leavesD5_r5.all checkLeafParam = true := rfl
private theorem r6_params_ok : leavesD5_r6.all checkLeafParam = true := rfl
private theorem r7_params_ok : leavesD5_r7.all checkLeafParam = true := rfl
private theorem r8_params_ok : leavesD5_r8.all checkLeafParam = true := rfl
private theorem r9_params_ok : leavesD5_r9.all checkLeafParam = true := rfl
private theorem r10_params_ok : leavesD5_r10.all checkLeafParam = true := rfl

theorem leavesD5List_valid_params :
    ∀ p ∈ leavesD5List, 2 ≤ p.r0 ∧ p.r0 ≤ p.n ∧ ValidLeafMode p.r0 5 p.mode := by
  intro p hp
  apply checkLeafParam_sound
  have hall : leavesD5List.all checkLeafParam = true := by
    simp only [leavesD5List, List.all_append,
      r5_params_ok, r6_params_ok, r7_params_ok, r8_params_ok, r9_params_ok, r10_params_ok,
      Bool.and_self]
  exact (List.all_eq_true.mp hall) p hp

def leafMatchesTuple (n r0 k11 k10 k01 : ℕ) (p : LeafD5) : Bool :=
  decide (p.n = n ∧ p.r0 = r0) &&
  match p.mode with
  | LeafMode.unsplit _ => true
  | LeafMode.light a b c _ => decide (a = k11 ∧ b = k10 ∧ c = k01)
  | LeafMode.r10Light => decide (r0 = 10)

lemma leafMatchesTuple_sound {sw : ProfileSortedWitness 5 16} {p : LeafD5}
    (h : leafMatchesTuple sw.n' sw.r₀ sw.k11 sw.k10 sw.k01 p = true) :
    LeafCompat sw p := by
  unfold LeafCompat
  cases hm : p.mode with
  | unsplit useT2a =>
    simp [leafMatchesTuple, hm] at h
    exact ⟨h.1, h.2, trivial⟩
  | light k11 k10 k01 useT2a =>
    simp [leafMatchesTuple, hm] at h
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩
  | r10Light =>
    simp [leafMatchesTuple, hm] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

private def keysR5 : List ℕ := (List.range 7).map (7 + ·)
private def keysR6 : List ℕ := (List.range 12).map (7 + ·)
private def keysR7a : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range 8).map (7 + ·)).flatMap fun n =>
    (profiles5 7).map fun (a, b, c) => (n, a, b, c)
private def keysR7b : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range 7).map (15 + ·)).flatMap fun n =>
    (profiles5 7).map fun (a, b, c) => (n, a, b, c)
private def keysR8 : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range 13).map (8 + ·)).flatMap fun n =>
    (profiles5 8).map fun (a, b, c) => (n, a, b, c)
private def keysR9 : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range 8).map (9 + ·)).flatMap fun n =>
    (profiles5 9).filterMap fun (a, b, c) =>
      if 1 ≤ a ∧ n = 16 then none else some (n, a, b, c)
private def keysR10 : List ℕ := [10, 12, 14, 16]

private theorem r5_cov_ok :
    keysR5.all (fun n => leavesD5_r5.any (leafMatchesTuple n 5 0 0 0)) = true := rfl
private theorem r6_cov_ok :
    keysR6.all (fun n => leavesD5_r6.any (leafMatchesTuple n 6 0 0 0)) = true := rfl
private theorem r7a_cov_ok :
    keysR7a.all (fun (n, a, b, c) => leavesD5_r7.any (leafMatchesTuple n 7 a b c)) = true := rfl
private theorem r7b_cov_ok :
    keysR7b.all (fun (n, a, b, c) => leavesD5_r7.any (leafMatchesTuple n 7 a b c)) = true := rfl
private theorem r8_cov_ok :
    keysR8.all (fun (n, a, b, c) => leavesD5_r8.any (leafMatchesTuple n 8 a b c)) = true := rfl
private theorem r9_cov_ok :
    keysR9.all (fun (n, a, b, c) => leavesD5_r9.any (leafMatchesTuple n 9 a b c)) = true := rfl
private theorem r10_cov_ok :
    keysR10.all (fun n => leavesD5_r10.any (leafMatchesTuple n 10 0 0 0)) = true := rfl

private lemma leafMatchesTuple_unsplit_any {n r0 a b c k11 k10 k01 : ℕ}
    {xs : List LeafD5} (hmode : ∀ p ∈ xs, ∃ t, p.mode = LeafMode.unsplit t)
    (h : xs.any (leafMatchesTuple n r0 a b c) = true) :
    xs.any (leafMatchesTuple n r0 k11 k10 k01) = true := by
  rcases List.any_eq_true.mp h with ⟨p, hp_mem, hp_m⟩
  rcases hmode p hp_mem with ⟨t, ht⟩
  refine List.any_eq_true.mpr ⟨p, hp_mem, ?_⟩
  simpa [leafMatchesTuple, ht] using hp_m

private lemma leafMatchesTuple_r10_any {n a b c k11 k10 k01 : ℕ}
    {xs : List LeafD5} (hmode : ∀ p ∈ xs, p.mode = LeafMode.r10Light)
    (h : xs.any (leafMatchesTuple n 10 a b c) = true) :
    xs.any (leafMatchesTuple n 10 k11 k10 k01) = true := by
  rcases List.any_eq_true.mp h with ⟨p, hp_mem, hp_m⟩
  have ht := hmode p hp_mem
  refine List.any_eq_true.mpr ⟨p, hp_mem, ?_⟩
  simpa [leafMatchesTuple, ht] using hp_m

private def isUnsplitLeaf (p : LeafD5) : Bool :=
  match p.mode with | LeafMode.unsplit _ => true | _ => false
private def isR10Leaf (p : LeafD5) : Bool :=
  match p.mode with | LeafMode.r10Light => true | _ => false

private theorem r5_unsplit_all : leavesD5_r5.all isUnsplitLeaf = true := rfl
private theorem r6_unsplit_all : leavesD5_r6.all isUnsplitLeaf = true := rfl
private theorem r10_r10_all : leavesD5_r10.all isR10Leaf = true := rfl

theorem leavesD5List_covered (sw : ProfileSortedWitness 5 16)
    (hcases : (sw.n', sw.r₀) ∈ casesD5C6)
    (hprof : (sw.k11, sw.k10, sw.k01) ∈ profiles5 sw.r₀)
    (hr9 : sw.r₀ = 9 → 1 ≤ sw.k11 → sw.n' ≤ 15) :
    ∃ p ∈ leavesD5List, LeafCompat sw p := by
  rcases (mem_casesD5C6_iff sw.n' sw.r₀).mp hcases with
    ⟨hr, hlo, hhi⟩ | ⟨hr, hlo, hhi⟩ | ⟨hr, hlo, hhi⟩ |
    ⟨hr, hlo, hhi⟩ | ⟨hr, hlo, hhi⟩ | ⟨hr, hlo, hhi, hev⟩
  · have hmem : sw.n' ∈ keysR5 := List.mem_map.mpr ⟨sw.n' - 7, List.mem_range.mpr (by omega), by omega⟩
    have hany0 := (List.all_eq_true.mp r5_cov_ok) sw.n' hmem
    have hany := leafMatchesTuple_unsplit_any (k11 := sw.k11) (k10 := sw.k10) (k01 := sw.k01) (fun p hp => by
      have hm := (List.all_eq_true.mp r5_unsplit_all) p hp
      cases hm' : p.mode <;> simp [isUnsplitLeaf, hm'] at hm
      exact ⟨_, rfl⟩) hany0
    rcases List.any_eq_true.mp hany with ⟨p, hp, hpm⟩
    refine ⟨p, by simp [leavesD5List, hp], leafMatchesTuple_sound ?_⟩
    simpa [hr] using hpm
  · have hmem : sw.n' ∈ keysR6 := List.mem_map.mpr ⟨sw.n' - 7, List.mem_range.mpr (by omega), by omega⟩
    have hany0 := (List.all_eq_true.mp r6_cov_ok) sw.n' hmem
    have hany := leafMatchesTuple_unsplit_any (k11 := sw.k11) (k10 := sw.k10) (k01 := sw.k01) (fun p hp => by
      have hm := (List.all_eq_true.mp r6_unsplit_all) p hp
      cases hm' : p.mode <;> simp [isUnsplitLeaf, hm'] at hm
      exact ⟨_, rfl⟩) hany0
    rcases List.any_eq_true.mp hany with ⟨p, hp, hpm⟩
    refine ⟨p, by simp [leavesD5List, hp], leafMatchesTuple_sound ?_⟩
    simpa [hr] using hpm
  · rw [hr] at hprof
    by_cases hle14 : sw.n' ≤ 14
    · have hmem : (sw.n', sw.k11, sw.k10, sw.k01) ∈ keysR7a :=
        List.mem_flatMap.mpr ⟨sw.n', List.mem_map.mpr ⟨sw.n' - 7, List.mem_range.mpr (by omega), by omega⟩,
          List.mem_map.mpr ⟨(sw.k11, sw.k10, sw.k01), hprof, rfl⟩⟩
      rcases List.any_eq_true.mp ((List.all_eq_true.mp r7a_cov_ok) _ hmem) with ⟨p, hp, hpm⟩
      exact ⟨p, by simp [leavesD5List, hp], leafMatchesTuple_sound (by simpa [hr] using hpm)⟩
    · have hmem : (sw.n', sw.k11, sw.k10, sw.k01) ∈ keysR7b :=
        List.mem_flatMap.mpr ⟨sw.n', List.mem_map.mpr ⟨sw.n' - 15, List.mem_range.mpr (by omega), by omega⟩,
          List.mem_map.mpr ⟨(sw.k11, sw.k10, sw.k01), hprof, rfl⟩⟩
      rcases List.any_eq_true.mp ((List.all_eq_true.mp r7b_cov_ok) _ hmem) with ⟨p, hp, hpm⟩
      exact ⟨p, by simp [leavesD5List, hp], leafMatchesTuple_sound (by simpa [hr] using hpm)⟩
  · rw [hr] at hprof
    have hmem : (sw.n', sw.k11, sw.k10, sw.k01) ∈ keysR8 :=
      List.mem_flatMap.mpr ⟨sw.n', List.mem_map.mpr ⟨sw.n' - 8, List.mem_range.mpr (by omega), by omega⟩,
        List.mem_map.mpr ⟨(sw.k11, sw.k10, sw.k01), hprof, rfl⟩⟩
    rcases List.any_eq_true.mp ((List.all_eq_true.mp r8_cov_ok) _ hmem) with ⟨p, hp, hpm⟩
    exact ⟨p, by simp [leavesD5List, hp], leafMatchesTuple_sound (by simpa [hr] using hpm)⟩
  · rw [hr] at hprof hr9
    have hmem : (sw.n', sw.k11, sw.k10, sw.k01) ∈ keysR9 := by
      refine List.mem_flatMap.mpr ⟨sw.n', List.mem_map.mpr ⟨sw.n' - 9, List.mem_range.mpr (by omega), by omega⟩,
        List.mem_filterMap.mpr ⟨(sw.k11, sw.k10, sw.k01), hprof, ?_⟩⟩
      by_cases hbad : 1 ≤ sw.k11 ∧ sw.n' = 16
      · have := hr9 rfl hbad.1; omega
      · simp [hbad]
    rcases List.any_eq_true.mp ((List.all_eq_true.mp r9_cov_ok) _ hmem) with ⟨p, hp, hpm⟩
    exact ⟨p, by simp [leavesD5List, hp], leafMatchesTuple_sound (by simpa [hr] using hpm)⟩
  · have hmem : sw.n' ∈ keysR10 := by
      rcases hev with ⟨m, hm⟩
      have : sw.n' = 10 ∨ sw.n' = 12 ∨ sw.n' = 14 ∨ sw.n' = 16 := by omega
      rcases this with h | h | h | h <;> simp [h, keysR10]
    have hany0 := (List.all_eq_true.mp r10_cov_ok) sw.n' hmem
    have hany := leafMatchesTuple_r10_any (k11 := sw.k11) (k10 := sw.k10) (k01 := sw.k01) (fun p hp => by
      have hm := (List.all_eq_true.mp r10_r10_all) p hp
      cases hm' : p.mode <;> simp [isR10Leaf, hm'] at hm
      rfl) hany0
    rcases List.any_eq_true.mp hany with ⟨p, hp, hpm⟩
    exact ⟨p, by simp [leavesD5List, hp], leafMatchesTuple_sound (by simpa [hr] using hpm)⟩

end Erdos149

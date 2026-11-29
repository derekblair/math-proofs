import HamiltonFiberListSpec
import Mathlib.Data.Nat.BitIndices
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace HamiltonFiberMaskSpec
open HamiltonFiberListSpec

theorem bits_erase (m y : Nat) (hy : m.testBit y = true) :
    (m - (1 <<< y)).bitIndices = m.bitIndices.erase y := by
  have hm : y ∈ m.bitIndices := Nat.mem_bitIndices.mpr hy
  have hp := (List.perm_cons_erase hm).map (fun i : Nat => 2^i)
  have hs := hp.sum_eq
  simp only [Nat.sum_map_two_pow_bitIndices, List.map_cons, List.sum_cons] at hs
  have hsort : (m.bitIndices.erase y).SortedLT :=
    List.sortedLT_iff_pairwise.mpr
      (List.Pairwise.sublist List.erase_sublist Nat.bitIndices_sorted.pairwise)
  have hx : m - (1 <<< y) = ((m.bitIndices.erase y).map (fun i : Nat => 2^i)).sum := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    omega
  rw [hx, Nat.bitIndices_sum_map_two_pow hsort]

theorem bits_isEmpty_iff (m : Nat) : m.bitIndices.isEmpty = true ↔ m = 0 := by
  constructor
  · intro h
    have h' : m.bitIndices = [] := List.isEmpty_iff.mp h
    simpa [h'] using (Nat.sum_map_two_pow_bitIndices m).symm
  · rintro rfl
    simp

theorem sum_by_filter (L : List Nat) (p : Nat → Bool) (F : Nat → Nat) :
    (L.map (fun i => if p i then F i else 0)).sum = ((L.filter p).map F).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih]

/-- Published neighbor/mask DFS, parameterized by the neighbor rows. -/
def countFrom (N : Nat → List Nat) (root x mask : Nat) : Nat → Nat
  | 0 => if mask == 0 && (N x).contains root then 1 else 0
  | fuel+1 => (N x).foldl (fun n y =>
      if mask.testBit y then n + countFrom N root y (mask - (1 <<< y)) fuel else n) 0

theorem countFrom_eq_dfs (N : Nat → List Nat) (hle : ∀ x, (N x).Nodup)
    (root fuel x mask : Nat) :
    countFrom N root x mask fuel =
      dfs (fun x y => y ∈ N x) root fuel x mask.bitIndices := by
  induction fuel generalizing x mask with
  | zero =>
    have hz : mask.bitIndices = [] ↔ mask = 0 := by
      rw [← List.isEmpty_iff, bits_isEmpty_iff]
    simp [countFrom, dfs, hz]
  | succ fu ih =>
    let g := fun y => dfs (fun x y => y ∈ N x) root fu y (mask.bitIndices.erase y)
    let good1 := (N x).filter mask.testBit
    let good2 := mask.bitIndices.filter (fun y => decide (y ∈ N x))
    have hperm : good1.Perm good2 := by
      apply (List.perm_ext_iff_of_nodup ((hle x).filter _) (Nat.bitIndices_nodup.filter _)).mpr
      intro v
      simp [and_comm]
    calc
      countFrom N root x mask (fu+1) =
          ((N x).map (fun y => if mask.testBit y then
            countFrom N root y (mask - (1 <<< y)) fu else 0)).sum := by
              simp only [countFrom, List.sum_eq_foldl, List.foldl_map]
              congr 1
              funext a y
              split <;> simp_all
      _ = (good1.map (fun y => countFrom N root y (mask - (1 <<< y)) fu)).sum := by
            simpa [good1] using sum_by_filter (N x) mask.testBit
              (fun y => countFrom N root y (mask - (1 <<< y)) fu)
      _ = (good1.map g).sum := by
            congr 1
            apply List.map_congr_left
            intro y hy
            have hy' : mask.testBit y = true := (List.mem_filter.mp hy).2
            rw [ih, bits_erase mask y hy']
      _ = (good2.map g).sum := (hperm.map g).sum_eq
      _ = dfs (fun x y => y ∈ N x) root (fu+1) x mask.bitIndices := by
            simpa [dfs, good2, g] using
              (sum_by_filter mask.bitIndices (fun y => decide (y ∈ N x)) g).symm

theorem countFrom_eq_fiber_length (N : Nat → List Nat) (hN : ∀ x, (N x).Nodup)
    (root next mask : Nat) (h : next ∈ N root) :
    countFrom N root next mask mask.bitIndices.length =
      (fiber (fun x y => y ∈ N x) root next mask.bitIndices).length := by
  rw [countFrom_eq_dfs N hN, fiber_length_eq_dfs, ite_eq_left h]

theorem bits_full (n : Nat) :
    ((1 <<< n) - 1).bitIndices = List.range n := by
  apply List.Perm.eq_of_sortedLE Nat.bitIndices_sorted.sortedLE (List.sortedLT_range n).sortedLE
  apply (List.perm_ext_iff_of_nodup Nat.bitIndices_nodup (List.nodup_range)).mpr
  intro i
  simp [Nat.shiftLeft_eq]

theorem bits_initial (n u v : Nat) (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    (((1 <<< n)-1) - (1 <<< u) - (1 <<< v)).bitIndices = ((List.range n).erase u).erase v := by
  have hu' : (((1 <<< n)-1 : Nat)).testBit u = true := by simp [Nat.shiftLeft_eq,hu]
  have hA := (bits_erase _ _ hu').trans (congrArg (·.erase u) (bits_full n))
  have hv' : ((((1 <<< n)-1) - (1 <<< u) : Nat)).testBit v = true := by
    apply Nat.mem_bitIndices.mp
    rw [hA, List.mem_erase_of_ne hne.symm, List.mem_range]
    exact hv
  rw [bits_erase _ _ hv', hA]

theorem initial_length (n u v : Nat) (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    (((1 <<< n)-1) - (1 <<< u) - (1 <<< v)).bitIndices.length = n-2 := by
  rw [bits_initial n u v hu hv hne]
  have hU : u ∈ List.range n := List.mem_range.mpr hu
  have hV : v ∈ (List.range n).erase u := by
    rw [List.mem_erase_of_ne hne.symm, List.mem_range]
    exact hv
  rw [List.length_erase_of_mem hV, List.length_erase_of_mem hU, List.length_range]
  omega

/-- Exact initializer of the published finite fiber-count recursion. -/
theorem initial_count_eq_fiber_length (N : Nat → List Nat) (hN : ∀ x, (N x).Nodup)
    (n u v : Nat) (hu : u < n) (hv : v < n) (hne : u ≠ v) (hAdj : v ∈ N u) :
    countFrom N u v (((1 <<< n)-1) - (1 <<< u) - (1 <<< v)) (n-2) =
      (fiber (fun x y => y ∈ N x) u v (((List.range n).erase u).erase v)).length := by
  rw [← initial_length n u v hu hv hne, countFrom_eq_fiber_length N hN _ _ _ hAdj,
    bits_initial n u v hu hv hne]

/-- Exact count as an equivalence with the type of full rooted traversals. -/
noncomputable def initial_count_equiv (N : Nat → List Nat) (hN : ∀ x, (N x).Nodup)
    (n u v : Nat) (hu : u < n) (hv : v < n) (hne : u ≠ v) (hAdj : v ∈ N u) :
    Fin (countFrom N u v (((1 <<< n)-1) - (1 <<< u) - (1 <<< v)) (n-2)) ≃
      {L : List Nat // RootedOn (fun x y => y ∈ N x) u v (List.range n) L} := by
  rw [initial_count_eq_fiber_length N hN n u v hu hv hne hAdj]
  exact rootedOnEquiv (fun x y => y ∈ N x) u v (List.range n)
    List.nodup_range (List.mem_range.mpr hu) (List.mem_range.mpr hv) hne

#print axioms initial_count_equiv
#print axioms initial_count_eq_fiber_length

#print axioms countFrom_eq_fiber_length
end HamiltonFiberMaskSpec

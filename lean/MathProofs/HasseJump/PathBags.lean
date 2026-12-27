import MathProofs.HasseJump.Intervals
import MathProofs.HasseJump.Construct

/-! # Explicit path decompositions in numerical vertex order -/

namespace HasseJump.PathBags
open Finset

abbrev Bags := List (List ℕ)

def width (w : Bags) := maxList (w.map List.length) - 1

theorem width_le (w : Bags) (k : ℕ) :
    width w ≤ k ↔ ∀ b ∈ w, b.length ≤ k+1 := by
  have sub (m : ℕ) : m - 1 ≤ k ↔ m ≤ k + 1 := by omega
  rw [width,sub]
  constructor
  · intro h b hb
    refine le_trans ?_ h
    exact le_maxList_of_mem (List.mem_map.mpr ⟨b,hb,rfl⟩)
  · intro h
    apply maxList_le
    intro j hj
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    exact h b hb

variable {n : ℕ} {K : Type} (A : Intervals (Fin n) K)

def row (i : ℕ) := (Frontier.listing (List.finRange n) (A.bagAt i)).map Fin.val

theorem row_length (i : ℕ) : (row A i).length = (A.bagAt i).card := by
  rw [row,List.length_map,Frontier.list_size (List.finRange n) (by simp) (List.nodup_finRange n)]

theorem mem_row (i : ℕ) (x : Fin n) :
    x.val ∈ row A i ↔ A.lo x ≤ i ∧ i ≤ A.hi x := by
  have mem := Frontier.listed (List.finRange n) (by simp) (A.bagAt i) x
  rw [row,List.mem_map]
  constructor
  · rintro ⟨y,hy,e⟩
    have eq : y = x := Fin.ext e
    subst y
    exact (mem_filter.mp (mem.mp hy)).2
  · exact fun h => ⟨x,mem.mpr (mem_filter.mpr ⟨mem_univ _,h⟩),rfl⟩

/-- The code is just the ordered list of bags. The endpoints and the
private labels witnessing the interval conditions need no encoding. -/
def Valid (G : Fin n → Fin n → Prop) (w : Bags) : Prop :=
  ∃ (J : Type) (B : Intervals (Fin n) J) (last : ℕ),
    B.Supports G ∧ (∀ x, B.lo x ≤ last) ∧ w = (List.range (last+1)).map (row B)

theorem Valid.path {G : Fin n → Fin n → Prop} {w : Bags} (h : Valid G w) :
    PathwidthLE G (width w) := by
  obtain ⟨J,B,last,support,begun,eq⟩ := h
  refine B.path_of_bags support begun ?_
  intro i hi
  rw [← row_length]
  apply (width_le w _).mp le_rfl
  rw [eq]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩

def active (lo hi : List ℕ) (i v : ℕ) :=
  decide (lo.getD v 0 ≤ i) && decide (i ≤ hi.getD v 0)

def emit (n : ℕ) (lo hi : List ℕ) : Bags :=
  (List.range (maxList lo + 1)).map fun i => (List.range n).filter (active lo hi i)

variable {lo hi : List ℕ} (low : ∀ v : Fin n, lo.getD v.val 0 = A.lo v)
    (high : ∀ v : Fin n, hi.getD v.val 0 = A.hi v)

include low high in
theorem emit_eq : emit n lo hi = (List.range (maxList lo + 1)).map (row A) := by
  unfold emit
  apply List.map_congr_left
  intro i _
  rw [row,← List.map_coe_finRange_eq_range,List.filter_map,Frontier.listing]
  have eq : active lo hi i ∘ Fin.val = fun v : Fin n => decide (v ∈ A.bagAt i) := by
    funext v
    change active lo hi i v.val = decide (v ∈ A.bagAt i)
    rw [active,low v,high v]
    apply Bool.eq_iff_iff.mpr
    simp [Intervals.bagAt]
  rw [eq]

include low high in
theorem emit_valid {G : Fin n → Fin n → Prop} (support : A.Supports G)
    (len : lo.length = n) : Valid G (emit n lo hi) := by
  refine ⟨K,A,maxList lo,support,?_,emit_eq A low high⟩
  intro v
  have lt : v.val < lo.length := by rw [len]; exact v.isLt
  rw [← low,getD_of_lt _ lt]
  exact le_maxList_of_mem (List.getElem_mem lt)

include low high in
theorem emit_bound [Fintype K] {k : ℕ} (size : Fintype.card K ≤ k+1) :
    width (emit n lo hi) ≤ k := by
  rw [width_le,emit_eq A low high]
  intro b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  rw [row_length]
  exact (A.bagAt_card i).trans size

end HasseJump.PathBags

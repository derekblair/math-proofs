import MathProofs.DyadicRank.MomentTwinPartners

/-! On symmetric supports a pair of equal augmented rows forces
the two diagonal bits, regardless of how the remaining bits were set. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Finset
open Route (Input)
open Sieve.Pinned (sources)
variable {n : ℕ} {N : Input n} {D : Fin n → Bool} {x y : Fin n}

def Undirected (N : Input n) : Prop := ∀ x y, y ∈ N x ↔ x ∈ N y

theorem Undirected.aug (h : Undirected N) (D : Fin n → Bool) :
    Undirected (augment N D) := by
  intro x y
  by_cases he : x = y
  · subst y
    exact Iff.rfl
  rw [off_diag N D (Ne.symm he),off_diag N D he,h x y]

theorem Undirected.column (h : Undirected N) (x : Fin n) :
    sources N x = (N x).toFinset := by
  ext y
  simp only [sources,mem_filter,mem_univ,true_and,List.mem_toFinset]
  exact h y x

theorem bit_forced (hn : ∀ a, a ∉ N a) (hne : x ≠ y)
    (he : (augment N D x).toFinset = (augment N D y).toFinset) :
    D x = true ↔ x ∈ N y := by
  have hx : x ∈ augment N D x ↔ D x = true := by
    by_cases e : D x = true
    · rw [augment,ite_eq_left e]
      exact iff_of_true List.mem_cons_self e
    · rw [augment,ite_eq_right e]
      exact iff_of_false (hn x) e
  rw [← hx,← List.mem_toFinset,he,List.mem_toFinset,off_diag N D hne]

theorem incompatible (h : Undirected N) (hn : ∀ a, a ∉ N a) (hne : x ≠ y)
    (he : (N x).toFinset = (N y).toFinset) : mixed N x ≠ true := by
  intro hx
  obtain ⟨z,hz,ht⟩ := (mixed_iff N x).mp hx
  have same (a : Fin n) : a ∈ N x ↔ a ∈ N y := by
    rw [← List.mem_toFinset,he,List.mem_toFinset]
  have hy : y ∉ N x := fun e => hn y ((same y).mp e)
  have hzy : y ≠ z := by rintro rfl; exact hy hz
  have ha : y ∈ uniform N true z :=
    (off_diag N (fun _ => true) hzy).mpr ((h y z).mp ((same z).mp hz))
  have hb : y ∈ uniform N true x := by
    rw [← List.mem_toFinset,ht,List.mem_toFinset]
    exact ha
  exact hy ((off_diag N (fun _ => true) hne.symm).mp hb)

end DyadicRank.MomentTwin

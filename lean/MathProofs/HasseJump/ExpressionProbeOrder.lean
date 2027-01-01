import MathProofs.HasseJump.ExpressionProbeWalk
import MathProofs.HasseJump.ExpressionProbeOrientation
import MathProofs.HasseJump.ExpressionExteriorReports

/-! # One order for both readings of every Hasse diagram -/

namespace HasseJump.Clique.Search.Probe
open HasseTreedepth Param Finset Cuts Exterior
open Profiles (target width)

abbrev Finder := ∀ p : Poset, Oracle (Fin p.code.N)

def Correct (ask : Finder) := ∀ p, Separates (target false p) (ask p)

def result (ask : Finder) (p : Poset) := walk (ask p) (p.code.N+1) univ ∅

def order (ask : Finder) (p : Poset) := (result ask p).1.map Fin.val

def budget (d : Bool) (k : ℕ) :=
  let u := limit k + limit k
  bif d then u+u else u

variable {ask : Finder}

theorem plan (p : Poset) :
    Plan (target false p) (width false p) (width false p + width false p) univ := by
  obtain ⟨_,h,_⟩ := (Profiles.original_spec false p).2.2
  exact necessary h

theorem record (ok : Correct ask) (p : Poset) :
    Record (target false p) (width false p) univ (result ask p) :=
  walk_spec (S := univ) (T := ∅) (plan p) (Parts.width_pos p false) (Cuts.reverse false p rfl)
    (ok p) (start _) (by simp) (by rw [card_univ,Fintype.card_fin]; omega)

theorem count (ok : Correct ask) (p : Poset) :
    (result ask p).2 ≤ (p.code.N-1) * 2^(3 * width false p + 1) := by
  simpa only [card_univ,Fintype.card_fin,limit] using (record ok p).count

theorem perm (ok : Correct ask) (p : Poset) : (order ask p).Perm (List.range p.code.N) := by
  have q := record ok p
  have h : (result ask p).1.Perm (List.finRange p.code.N) := by
    apply (List.perm_ext_iff_of_nodup q.clean (List.nodup_finRange _)).mpr
    intro i
    rw [← List.mem_toFinset,q.names]
    simp
  rw [← List.map_coe_finRange_eq_range]
  exact h.map Fin.val

theorem supports (ok : Correct ask) (p : Poset) (d : Bool) :
    Supports d p (intervals p.code.N (order ask p)) (budget d (width false p)) := by
  have base : Supports false p (intervals p.code.N (order ask p)) (budget false (width false p)) := by
    simpa only [List.nil_append,List.append_nil,order,Supports,budget,Bool.cond_false] using
      (record ok p).layout [] []
  cases d
  · exact base
  · exact orient (p := p) base

theorem budget_le (d : Bool) (p : Poset) :
    budget d (width false p) ≤ budget d (width d p) := by
  cases d
  · exact le_rfl
  have le : width false p ≤ width true p := (width_comparison p).1
  have u : limit (width false p) ≤ limit (width true p) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.add_le_add (Nat.add_le_add u u) (Nat.add_le_add u u)

theorem admits (ok : Correct ask) (p : Poset) (d : Bool) :
    AdmitsOn d p (intervals p.code.N (order ask p)) (budget d (width d p)) := by
  refine (supports ok p d).admits ?_ (budget_le d p)
  have h : 0 < limit (width d p) := Nat.pow_pos (by decide)
  unfold budget
  cases d <;> simp only [Bool.cond_false,Bool.cond_true] <;> omega

theorem orders {M : CostModel} {d : Bool} {A : Poset → Prop} (ok : Correct ask)
    (fast : Fast M d A (order ask)) : Orders M d A (budget d) :=
  ⟨_,fast,fun p _ => ⟨perm ok p,admits ok p d⟩⟩

end HasseJump.Clique.Search.Probe

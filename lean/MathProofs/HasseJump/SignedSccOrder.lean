import MathProofs.HasseJump.SignedStrata
import MathProofs.HasseJump.SignedSccReach
import MathProofs.HasseJump.SignedIntervalWinners

/-! # The order internal to strong components

All vertex names and both weight matrices stay in place. The same
selection is legal on both inputs, with exactly the same score.
-/

namespace HasseJump.Clique.Active.Scc
open HasseTreedepth Param CountProgram SignedDecisions
open Targets (Source)

variable (x : Source)

def keep (i j : ℕ) := Interval.edge x i j && decide (label x i = label x j)

theorem keep_iff (a b : Fin x.1.code.N) :
    keep x a.val b.val = true ↔ x.1.code.rel a b ∧ label x a.val = label x b.val := by
  rw [keep,Bool.and_eq_true,Interval.edge_iff,decide_eq_true_eq]

def order : Poset where
  code := ⟨x.1.code.N,fun a b => keep x a.val b.val⟩
  isPoset := by
    show IsStrictOrder _ (fun a b : Fin x.1.code.N => keep x a.val b.val = true)
    refine { irrefl := fun a h => x.1.isPoset.irrefl a ((keep_iff x a a).mp h).1,
             trans := ?_ }
    intro a b c h g
    obtain ⟨ab,e⟩ := (keep_iff x a b).mp h
    obtain ⟨bc,f⟩ := (keep_iff x b c).mp g
    exact (keep_iff x a c).mpr ⟨x.1.isPoset.trans a b c ab bc,e.trans f⟩

def cut : Source := (order x,x.2)

theorem rel_iff (a b : Fin x.1.code.N) :
    (order x).code.rel a b ↔ x.1.code.rel a b ∧ label x a.val = label x b.val :=
  keep_iff x a b

theorem cover_iff (a b : Fin x.1.code.N) :
    Covers (order x).code.rel a b ↔ Covers x.1.code.rel a b ∧ label x a.val = label x b.val :=
  Strata.internal (c := fun i : Fin x.1.code.N => label x i.val) (mono x) (rel_iff x) a b

theorem active_iff_cut (a : Fin x.1.code.N) : active (cut x) a ↔ active x a := by
  have eq (i j : Fin x.1.code.N) :
      (Covers (order x).code.rel i j ∧ 0 ≤ wt x (i,j)) ↔
      (Covers x.1.code.rel i j ∧ 0 ≤ wt x (i,j)) := by
    rw [cover_iff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,tie x i j h.1 h.2⟩,h.2⟩⟩
  exact (active_iff (cut x) a).trans
    ((exists_congr fun b => or_congr (eq a b) (eq b a)).trans (active_iff x a).symm)

private local instance order_dec :
    DecidableRel (α := Fin x.1.code.N) (β := Fin x.1.code.N) (order x).code.rel :=
  fun a b => inferInstanceAs (Decidable (keep x a.val b.val = true))

theorem legal_iff (S : Selection (Fin x.1.code.N)) :
    Legal (order x).code.rel (wt x) S ↔ Legal x.1.code.rel (wt x) S :=
  Strata.legal (R := x.1.code.rel) (T := (order x).code.rel)
    (c := fun i : Fin x.1.code.N => label x i.val) (mono x) (rel_iff x) (tie x) S

theorem winners_eq : opt (cut x) = opt x := by
  have hR : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  have hT : IsStrictOrder (Fin x.1.code.N) (order x).code.rel := (order x).isPoset
  exact Strata.winners_eq (R := x.1.code.rel) (T := (order x).code.rel) (w := wt x)
    (c := fun i : Fin x.1.code.N => label x i.val) (mono x) (rel_iff x) (tie x)

theorem optimum_eq : maxSel (clip (wt x)) (coversB (X := Fin (order x).code.N) (order x).code.rel) =
    maxSel (clip (wt x)) (coversB x.1.code.rel) := by
  have hR : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  have hT : IsStrictOrder _ (order x).code.rel := (order x).isPoset
  exact transfer_value (R := (order x).code.rel) (T := x.1.code.rel)
    (w := wt x) (v := wt x) (name := id) (fun _ _ e => e)
    (fun S => (legal_iff x S).mp) (fun _ _ a b _ => ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩)
    (fun S h => ⟨S,(legal_iff x S).mpr h,rfl⟩) (fun _ _ _ _ _ => rfl)

end HasseJump.Clique.Active.Scc

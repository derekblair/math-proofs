import MathProofs.HasseJump.ExpressionCutMasks

/-! # Deciding both budgets on lists of natural numbers

Use a successful support as a mask for a split. Intersecting the mask
with the current support is harmless because we check both children
again, and every feasible left child is itself an available mask.
-/

namespace HasseJump.Clique.Search.Cuts.Numeric
open HasseTreedepth Param Finset
open Profiles (target)

def listed (xs : Masks) (a : List ℕ) := xs.any (eqN a)

theorem listed_iff (xs : Masks) (a : List ℕ) : listed xs a = true ↔ a ∈ xs := by
  simp [listed,List.any_eq_true,eqN_iff]

variable (d : Bool) (p : Poset)

def pairBit (b : ℕ) (old : Masks) (s w : List ℕ) :=
  let a := takeIn s w
  let r := takeOut s w
  decide (0 < a.length) && (decide (0 < r.length) &&
    (listed old a && (listed old r && decide (count d p a + count d p r ≤ b))))

def keep (k b : ℕ) (old : Masks) (s : List ℕ) :=
  decide (count d p s ≤ k) && (decide (s.length ≤ 1) || old.any (pairBit d p b old s))

def update (k b : ℕ) (xs old : Masks) := xs.filter (keep d p k b old)

def run (k b t : ℕ) := (update d p k b (bank p.code.N))^[t] []

theorem run_iff (k b t : ℕ) (S : Finset (Fin p.code.N)) :
    code S ∈ run d p k b t ↔ S ∈ table (target d p) k b t := by
  induction t generalizing S with
  | zero => simp [run,table]
  | succ t ih =>
    have eq : run d p k b (t+1) =
        update d p k b (bank p.code.N) (run d p k b t) := Function.iterate_succ_apply' _ _ _
    rw [eq,update,List.mem_filter,table,step,mem_filter,and_iff_right (stored S),
      and_iff_right (mem_powerset.mpr (subset_univ S)),keep,Bool.and_eq_true,count_eq,
      decide_eq_true_eq,Bool.or_eq_true,code_length,decide_eq_true_eq,List.any_eq_true]
    refine and_congr_right fun _ => or_congr Iff.rfl ?_
    constructor
    · rintro ⟨w,_,ok⟩
      obtain ⟨A,hA,l,r⟩ := parts S w
      refine ⟨A,hA,?_⟩
      simpa only [pairBit,l,r,Bool.and_eq_true,decide_eq_true_eq,listed_iff,
        code_length,card_pos,count_eq,ih] using ok
    · rintro ⟨A,hA,ok⟩
      obtain ⟨l,r⟩ := select S (mem_powerset.mp hA)
      refine ⟨code A,(ih A).mpr ok.2.2.1,?_⟩
      simpa only [pairBit,l,r,Bool.and_eq_true,decide_eq_true_eq,listed_iff,
        code_length,card_pos,count_eq,ih] using ok

def probe (k b : ℕ) := listed (run d p k b (p.code.N+1)) (List.range p.code.N)

theorem probe_eq (k b : ℕ) : probe d p k b = test (target d p) k b := by
  apply Bool.eq_iff_iff.mpr
  rw [probe,listed_iff,← full,run_iff,test,decide_eq_true_eq,Fintype.card_fin]

end HasseJump.Clique.Search.Cuts.Numeric

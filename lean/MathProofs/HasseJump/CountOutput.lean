import MathProofs.HasseJump.CountProgram
import MathProofs.HasseJump.ExtremaAnswer
import MathProofs.HasseJump.RankQueries
import MathProofs.HasseJump.SlotIndex

/-! # Exact counts from signed root tables

The supplied plan locates the integer coefficients, one address per
row. A flag says which rows pass the test. The readout selects them,
applies the root sign and runs the arithmetic at width 2n+1.
-/

namespace HasseJump.CountProgram
open Binary (Word value)
open HasseTreedepth Param Finset

abbrev Flags := List (ℕ × Bool)

/-- At the end of the plan the two initial constants are at addresses
p.length and p.length+1. -/
def output (n : ℕ) (p : Plan) (flags : Flags) : Line :=
  flags.flatMap fun r => bif r.2 then [(p.length + n%2,r.1)] else []

def finish (n : ℕ) (p : Plan) (flags : Flags) : Word :=
  run (2*n+1) p (output n p flags)

theorem finish_length (n : ℕ) (p : Plan) (flags : Flags) :
    (finish n p flags).length = 2*n+1 :=
  line_length _ _ _

theorem pts_output {M : CostModel} :
    PTS M fun q : ℕ × Plan × Flags => output q.1 q.2.1 q.2.2 := by
  have n : PTS M fun q : ℕ × Plan × Flags => q.1 := PTS.fst
  have p : PTS M fun q : ℕ × Plan × Flags => q.2.1 := PTS.snd.fst'
  have sign := (PTS.length' p).add (n.mod (PTS.const 2))
  exact PTS.flatMap₂ (F := fun (q : ℕ × Plan × Flags) (r : ℕ × Bool) =>
      bif r.2 then [(q.2.1.length + q.1%2,r.1)] else []) PTS.snd.snd'
      (PTS.cond' PTS.snd.snd' (PTS.cons' ((pts_up sign).pair PTS.snd.fst') (PTS.const []))
        (PTS.const []))

theorem pts_finish {M : CostModel} :
    PTS M fun q : ℕ × Plan × Flags => finish q.1 q.2.1 q.2.2 := by
  have n : PTS M fun q : ℕ × Plan × Flags => q.1 := PTS.fst
  have p : PTS M fun q : ℕ × Plan × Flags => q.2.1 := PTS.snd.fst'
  exact ((((PTS.const 2).mul n).add (PTS.const 1)).pair (p.pair pts_output)).comp pts_run

theorem sign_address (p : Plan) (n : ℕ) :
    (integers p).getD (p.length + n%2) 0 = Sheets.polarity n := by
  induction p using List.reverseRecOn with
  | nil =>
    have eq : Sheets.polarity n = Sheets.polarity (n%2) := by
      calc
        _ = Sheets.polarity (n%2 + 2*(n/2)) := congrArg Sheets.polarity (Nat.mod_add_div n 2).symm
        _ = _ := by
          rw [Sheets.polarity_add,show 2*(n/2) = n/2 + n/2 by omega,
            Sheets.polarity_add,Sheets.polarity_sq,mul_one]
    rw [eq]
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h|h <;> rw [h] <;> rfl
  | append_singleton p l ih =>
    have step : integers (p ++ [l]) = integerLine (integers p) l :: integers p := by
      simp only [integers,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [step,List.length_append,List.length_singleton,Nat.add_right_comm p.length 1 (n%2),
      List.getD_cons_succ]
    exact ih

/-- The link from semantic tables to coded inputs. Tests and addresses
are supplied, without requiring the row keys to have a machine encoding. -/
def Reads {A : Type} (p : Plan) (flags : Flags) (rows : List (A × ℤ)) (test : A → ℤ) : Prop :=
  ∃ wire : A × ℤ → ℕ × Bool, flags = rows.map wire ∧
    ∀ r ∈ rows, (integers p).getD (wire r).1 0 = r.2 ∧
      (if (wire r).2 then (1 : ℤ) else 0) = test r.1

variable {p : Plan} {flags : Flags}

theorem output_eq {A : Type} {rows : List (A × ℤ)} {test : A → ℤ}
    (h : Reads p flags rows test) (n : ℕ) :
    integerLine (integers p) (output n p flags) =
      Sheets.polarity n * (rows.map fun r => r.2 * test r.1).sum := by
  obtain ⟨wire,rfl,ok⟩ := h
  induction rows with
  | nil => simp [output,integerLine]
  | cons r rows ih =>
    obtain ⟨addr,flag⟩ := ok r List.mem_cons_self
    specialize ih (fun a m => ok a (List.mem_cons_of_mem r m))
    simp only [integerLine,output,List.map_cons,List.flatMap_cons,List.map_append,
      List.sum_append,List.sum_cons,mul_add] at ih ⊢
    refine congrArg₂ (· + ·) ?_ ih
    rw [← flag]
    cases (wire r).2 with
    | false =>
      rw [Bool.cond_false,List.map_nil,List.sum_nil,ite_eq_right Bool.false_ne_true,
        mul_zero,mul_zero]
    | true =>
      rw [Bool.cond_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero,ite_eq_left rfl,mul_one,sign_address,addr]

theorem finish_eq {A : Type} {rows : List (A × ℤ)} {test : A → ℤ} {n count : ℕ}
    (h : Reads p flags rows test)
    (eq : Sheets.polarity n * (rows.map fun r => r.2 * test r.1).sum = (count : ℤ))
    (le : count ≤ 2^(2*n)) : value (finish n p flags) = count := by
  apply run_exact ((output_eq h n).trans eq)
  rw [pow_succ]
  have : 0 < 2^(2*n) := Nat.pow_pos (by decide)
  omega

open scoped Classical

/-- An optimal-subset count under arbitrary edge decisions on the
automatically selected separator schedule, including inconsistent ones. -/
theorem separator (P : Poset) (v : Sheets.Weight (Fin P.code.N))
    (d : PrefixRank.Decisions (Fin P.code.N × Fin P.code.N))
    (h : Reads p flags
      (Sheets.optimal (Sheets.fixes d) v (Sheets.selected P) (coversB P.code.rel))
      (fun r => Sheets.atLevel (coversB P.code.rel) d (Sheets.baseline P v) r.1 r.2)) :
    value (finish P.code.N p flags) = Sheets.counter P v d := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  apply finish_eq h
  · change Sheets.optimumMass P v d = ((Sheets.optimumMass P v d).toNat : ℤ)
    rw [Sheets.optimumMass_eq,SignedDecisions.mass_eq,Int.toNat_natCast]
  · rw [Sheets.counter_eq]
    have bound := Clique.Slots.family_bound (E := coversB P.code.rel)
      (PrefixRank.fiber SignedDecisions.bit (SignedDecisions.winners v P.code.rel) d)
      (fun S m => ((SignedDecisions.mem_winners v P.code.rel S).mp
        ((PrefixRank.mem_fiber _ _).mp m).1).1)
    simpa only [Fintype.card_fin] using bound

/-- One unconditioned bin on any ranked directed presentation. The empty
carrier uses the separate constant case of Extrema.histogram. -/
theorem expression {V K : Type} [DecidableEq V] [Fintype V] [Nonempty V]
    [DecidableEq K] [Nonempty K] {t : Clique.Term V K} {E : V → V → Bool}
    (pres : t.Presents true (fun x y => E x y = true))
    (d : V → ℕ) (hd : ∀ x y, E x y = true → d x < d y) (j : ℕ)
    (h : Reads p flags (Extrema.table t (fun _ _ => False) false)
      (fun r => if r.2 = j then 1 else 0)) :
    value (finish (Fintype.card V) p flags) =
      (univ.filter fun S => Feasible E S ∧ cardRel S = j).card := by
  apply finish_eq h
  · have eq := Extrema.histogram_ranked pres d hd j
    rw [Extrema.histogram,dite_eq_left (inferInstance : Nonempty V)] at eq
    exact eq
  · exact Clique.Slots.family_bound (E := E) _ fun _ m => (mem_filter.mp m).2.1

end HasseJump.CountProgram

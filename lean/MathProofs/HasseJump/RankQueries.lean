import MathProofs.HasseJump.RankAutomatic

/-! # Conditioned histograms and indices of optimal required subsets -/
namespace HasseJump.Sheets
open Finset SignedDecisions PrefixRank HasseTreedepth Param
open Frontier.Transfer.Traversal
open scoped Classical
noncomputable section

variable {V : Type} (E : Arcs V) (p : Decisions (V × V))

def fixes : Rule V := fun e b => ∀ q ∈ p, q.1 = e → b = q.2

def outside : Prop := ∀ q ∈ p, E q.1.1 q.1.2 = false → false = q.2

theorem split_prefix {S : Arcs V} (sub : ∀ x y, S x y → E x y) :
    accepts bit p S ↔ outside E p ∧ ∀ x y, E x y → fixes p (x,y) (S x y) := by
  constructor
  · intro h
    constructor
    · intro q hq e
      have t : S q.1.1 q.1.2 = false :=
        Bool.eq_false_iff.mpr fun a => Bool.eq_false_iff.mp e (sub _ _ a)
      exact t.symm.trans (h q hq)
    · intro x y _ q hq e
      have u := h q hq
      rw [e] at u
      exact u
  · rintro ⟨off,on⟩ q hq
    cases a : E q.1.1 q.1.2 with
    | false =>
      have t : S q.1.1 q.1.2 = false :=
        Bool.eq_false_iff.mpr fun u => Bool.eq_false_iff.mp a (sub _ _ u)
      exact t.trans (off q hq a)
    | true => exact on _ _ a q hq rfl

variable [Fintype V] (w : Weight V) (z : ℤ)

def atLevel : Test := fun _ y => if y = z ∧ outside E p then 1 else 0

def statistic (T : Arcs V) : ℤ := if score w T = z ∧ accepts bit p T then 1 else 0

theorem output_cell (b : List V) (f : V → ℕ) :
    cell (fixes p) w E b f (atLevel E p z) = observe E (statistic p w z) f := by
  by_cases h : Real E (tied E f) f
  · have spec := split_prefix E p h.1
    simp only [cell,observe,if_pos h,statistic,atLevel]
    by_cases u : Legal (fixes p) E f
    · have on := ((legal_iff _).mp u).2
      rw [if_pos u]
      by_cases t : score w (tied E f) = z ∧ outside E p
      · rw [if_pos t,if_pos (And.intro t.1 (spec.mpr ⟨t.2,on⟩))]
      · have no : ¬ (score w (tied E f) = z ∧ accepts bit p (tied E f)) :=
          fun a => t ⟨a.1,(spec.mp a.2).1⟩
        rw [if_neg t,if_neg no]
    · have no : ¬ (score w (tied E f) = z ∧ accepts bit p (tied E f)) :=
        fun a => u ((legal_iff _).mpr ⟨h,(spec.mp a.2).2⟩)
      rw [if_neg u,if_neg no,mul_zero]
  · have no : ¬ Legal (fixes p) E f := fun u => h ((legal_iff _).mp u).1
    simp only [cell,observe,if_neg no,if_neg h]

variable [DecidableEq V] (lt : V → V → Prop) [DecidableRel lt] [IsStrictOrder V lt]

theorem root_count (b : List V) :
    polarity (Fintype.card V) *
      model (fixes p) w univ b (coversB lt) (atLevel (coversB lt) p z) = mass w lt z p := by
  obtain ⟨d,hd⟩ := coversB_labelable (lt := lt)
  unfold model
  simp_rw [output_cell]
  rw [statistics d hd,mass_eq]
  unfold statistic
  rw [sum_boole]
  apply congrArg (fun n : ℕ => (n : ℤ))
  apply congrArg Finset.card
  ext T
  simp only [mem_filter,mem_univ,true_and]

variable (P : Poset) (v : Weight (Fin P.code.N)) (a : Decisions (Fin P.code.N × Fin P.code.N))

def query (H : Finset ℤ) (target : ℤ) : ℤ :=
  let C := coversB P.code.rel
  polarity P.code.N * read (evaluate (fixes a) v H (selected P) C) (atLevel C a target)

theorem query_eq (H : Finset ℤ) (span : Spans v H) (target : ℤ) :
    query P v a H target = mass v P.code.rel target a := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  have h := selected_sound P (fixes a) v H span
  have ok : Frontier.Supported (Covers P.code.rel) univ (coversB P.code.rel) :=
    fun _ _ e => ⟨mem_univ _,mem_univ _,of_decide_eq_true e⟩
  let C := coversB P.code.rel
  have eq := congrFun (h.correct C ok) (atLevel C a target)
  refine (congrArg (fun x : ℤ => polarity P.code.N * x) eq).trans ?_
  simpa only [Fintype.card_fin] using root_count a v target P.code.rel (selected P).root

theorem histogram (j : ℕ) :
    query P (fun _ => 1) a (sizes P.code.N) j =
      ((univ.filter fun T : Arcs (Fin P.code.N) =>
        Feasible (coversB P.code.rel) T ∧ cardRel T = j ∧ accepts bit a T).card : ℤ) := by
  have s : Spans (fun _ : Fin P.code.N × Fin P.code.N => 1) (sizes P.code.N) := by
    simpa only [Fintype.card_fin] using (sizes_span (V := Fin P.code.N))
  rw [query_eq P _ a _ s,mass_eq]
  simp [unit_score]

/-- The target comes from an unconditioned nonnegative run. -/
def baseline := Frontier.score ((selected P).eval (clip v) (coversB P.code.rel))

theorem baseline_eq : baseline P v = maxSel (clip v) (coversB P.code.rel) := by
  have h := selected_sound P (fun _ _ => True) v _ (window_span v)
  exact Frontier.score_eq (h.numeric (coversB P.code.rel)
    fun _ _ e => ⟨mem_univ _,mem_univ _,of_decide_eq_true e⟩)

/-- This counter never tabulates an interval of integer scores. -/
def optimumMass : ℤ :=
  let C := coversB P.code.rel
  polarity P.code.N * read (optimal (fixes a) v (selected P) C)
    (atLevel C a (baseline P v))

theorem optimumMass_eq :
    optimumMass P v a = mass v P.code.rel (baseline P v) a := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  let C := coversB P.code.rel
  let k := atLevel C a (baseline P v)
  have h := selected_sound P (fixes a) v _ (window_span v)
  have ok : Frontier.Supported (Covers P.code.rel) univ C :=
    fun _ _ e => ⟨mem_univ _,mem_univ _,of_decide_eq_true e⟩
  have matchRoot : Match v C (selected P).root k k := by
    intro S f r z _
    refine ⟨rfl,fun strict => ?_⟩
    have upper : selectionWeight (clip v) S ≤ baseline P v := by
      rw [baseline_eq]
      exact le_maxSel _ r
    have ne : z ≠ (baseline P v : ℤ) := by omega
    exact ite_eq_right (fun t => ne t.1)
  have peak := h.peak C ok k k matchRoot
  change polarity P.code.N * read (optimal (fixes a) v (selected P) C) k = _
  rw [peak]
  simpa only [Fintype.card_fin] using
    root_count a v (baseline P v) P.code.rel (selected P).root

def counter : ℕ := (optimumMass P v a).toNat

theorem counter_eq : counter P v a = (fiber bit (winners v P.code.rel) a).card := by
  rw [counter,optimumMass_eq,baseline_eq]
  exact SignedDecisions.count_eq v P.code.rel a

theorem indices (es : List (Fin P.code.N × Fin P.code.N))
    (all : ∀ x y, coversB P.code.rel x y → (x,y) ∈ es) :
    let c := counter P v
    let W := winners v P.code.rel
    (∀ T ∈ W, PrefixRank.rank bit c T es [] < c [] ∧
      unrank c es [] (PrefixRank.rank bit c T es []) = es.map (fun e => bit e T)) ∧
    ∀ i, i < c [] → ∃ T ∈ W, PrefixRank.rank bit c T es [] = i ∧
      unrank c es [] i = es.map (fun e => bit e T) := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  exact PrefixRank.inverse bit _ (counter P v) (counter_eq P v) es
    (cover_separates _ es all _ fun T h => ((mem_winners v P.code.rel T).mp h).1)

end
end HasseJump.Sheets

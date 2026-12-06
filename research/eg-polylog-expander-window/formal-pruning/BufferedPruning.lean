import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Init.Omega
import Mathlib.Tactic.Tauto

namespace BufferedPruning

variable {V : Type*} [DecidableEq V] (G : V → V → Prop) [DecidableRel G]

def arcs (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter fun p => G p.1 p.2

omit [DecidableEq V] in
theorem mem_arcs {A B : Finset V} {p : V × V} :
    p ∈ arcs G A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ G p.1 p.2 := by
  simp [arcs, and_assoc]

theorem card_arcs_subadd (A B X Y : Finset V) (h : X ⊆ Y) :
    (arcs G (A ∪ B) X).card ≤ (arcs G A Y).card + (arcs G B X).card := by
  calc
    _ ≤ (arcs G A Y ∪ arcs G B X).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hu, hx, ha⟩ := (mem_arcs G).mp hx
      rcases Finset.mem_union.mp hu with hu | hu
      · exact Finset.mem_union_left _ ((mem_arcs G).mpr ⟨hu, h hx, ha⟩)
      · exact Finset.mem_union_right _ ((mem_arcs G).mpr ⟨hu, hx, ha⟩)
    _ ≤ _ := Finset.card_union_le _ _

omit [DecidableEq V] in
theorem card_arcs_reverse (hSym : Symmetric G) (A B : Finset V) :
    (arcs G A B).card = (arcs G B A).card := by
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha, hb, hab⟩ := (mem_arcs G).mp hp
    exact (mem_arcs G).mpr ⟨hb, ha, hSym hab⟩
  · intro i _ j _ h
    exact congrArg Prod.swap h
  · intro p hp
    obtain ⟨hb, ha, hba⟩ := (mem_arcs G).mp hp
    exact ⟨p.swap, (mem_arcs G).mpr ⟨ha, hb, hSym hba⟩, rfl⟩

theorem card_arcs_right_union (hSym : Symmetric G) (A B C : Finset V) :
    (arcs G A (B ∪ C)).card ≤ (arcs G A B).card + (arcs G A C).card := by
  rw [card_arcs_reverse G hSym A (B ∪ C), card_arcs_reverse G hSym A B,
    card_arcs_reverse G hSym A C]
  exact card_arcs_subadd G B C A A (by rfl)

theorem card_arcs_left_deg (ambient A B : Finset V) (D : Nat) (hB : B ⊆ ambient)
    (hd : ∀ a ∈ A, (ambient.filter fun b => G a b).card ≤ D) :
    (arcs G A B).card ≤ D * A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [arcs]
  | @insert a A ha ih =>
    have hin : (arcs G ({a} : Finset V) B).card ≤ D := by
      have hm : (arcs G ({a} : Finset V) B).card ≤
          (ambient.filter fun b => G a b).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.2) ?_ ?_
        · intro x hx
          obtain ⟨hf, hs, hxs⟩ := (mem_arcs G).mp hx
          have eq := Finset.mem_singleton.mp hf
          exact Finset.mem_filter.mpr ⟨hB hs, eq ▸ hxs⟩
        · intro x hx y hy heq
          have hxa := Finset.mem_singleton.mp ((mem_arcs G).mp hx).1
          have hya := Finset.mem_singleton.mp ((mem_arcs G).mp hy).1
          exact Prod.ext (hxa.trans hya.symm) heq
      exact hm.trans (hd a (Finset.mem_insert_self a A))
    have hih := ih (fun x hx => hd x (Finset.mem_insert_of_mem hx))
    have hj := card_arcs_subadd G ({a} : Finset V) A B B (by rfl)
    rw [Finset.singleton_union] at hj
    rw [Finset.card_insert_of_notMem ha, Nat.mul_succ]
    exact hj.trans (by omega)

variable (ambient Z : Finset V)

inductive Trace : Finset V → Nat → Prop
  | start : Trace ∅ 0
  | peel {P U : Finset V} {budget : Nat} :
      Trace P budget →
      U ⊆ ambient →
      Trace (P ∪ U) (budget + (arcs G U (ambient \ (Z ∪ (P ∪ U)))).card)

theorem trace_budget {P : Finset V} {b : Nat} (h : Trace G ambient Z P b) :
    (arcs G P (ambient \ (Z ∪ P))).card ≤ b := by
  induction h with
  | start => simp [arcs]
  | @peel P U b _ _ ih =>
    have hs : ambient \ (Z ∪ (P ∪ U)) ⊆ ambient \ (Z ∪ P) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      tauto
    have := card_arcs_subadd G P U _ _ hs
    omega

theorem trace_subset {P : Finset V} {b : Nat} (h : Trace G ambient Z P b) :
    P ⊆ ambient := by
  induction h with
  | start => simp
  | peel _ hU ih => exact Finset.union_subset ih hU

theorem trace_original_cut {P : Finset V} {b D : Nat} (h : Trace G ambient Z P b)
    (hSym : Symmetric G) (hZ : ∀ a ∈ Z, (ambient.filter fun x => G a x).card ≤ D) :
    (arcs G P (ambient \ P)).card ≤ b+D*Z.card := by
  have hsub : ambient \ P ⊆ (ambient \ (Z ∪ P)) ∪ Z := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
    tauto
  have hu : (arcs G P (ambient \ P)).card ≤
      (arcs G P ((ambient \ (Z ∪ P)) ∪ Z)).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hl, hr, ha⟩ := (mem_arcs G).mp hx
    exact (mem_arcs G).mpr ⟨hl,hsub hr,ha⟩
  have hr := card_arcs_right_union G hSym P (ambient \ (Z ∪ P)) Z
  have hb := trace_budget G ambient Z h
  -- Only edges from peeled vertices to Z need charging. The bounded-degree
  -- lemma applies with the entire ambient on the destination side.
  have hp := trace_subset G ambient Z h
  have hd' := card_arcs_left_deg G ambient Z P D hp hZ
  rw [card_arcs_reverse G hSym Z P] at hd'
  omega

/-- A bounded-budget trace of actual peeled batches.  The natural numbers
`scale` and `rate` represent a rational edge-expansion threshold. -/
inductive BoundedTrace (scale rate : Nat) : Finset V → Prop
  | start : BoundedTrace scale rate ∅
  | peel {P U : Finset V} :
      BoundedTrace scale rate P → U ⊆ ambient → Disjoint P U →
      scale * (arcs G U (ambient \ (Z ∪ (P ∪ U)))).card ≤ rate * U.card →
      BoundedTrace scale rate (P ∪ U)

theorem bounded_trace_budget {P : Finset V} {scale rate : Nat}
    (h : BoundedTrace G ambient Z scale rate P) :
    ∃ b, Trace G ambient Z P b ∧ scale*b ≤ rate*P.card := by
  induction h with
  | start => exact ⟨0, .start, by simp⟩
  | @peel P U _ hU hdisj hcut ih =>
    obtain ⟨b, ht, hb⟩ := ih
    refine ⟨_, .peel ht hU, ?_⟩
    rw [Nat.mul_add, Finset.card_union_of_disjoint hdisj, Nat.mul_add]
    exact Nat.add_le_add hb hcut

/-- Quantitative upper bound on peeled mass before the original expansion
threshold ceases to apply. No disjointness between the original deletion and
the peeled union is needed for this (possibly weaker) estimate. -/
theorem peeled_mass {P : Finset V} {scale rate D : Nat}
    (h : BoundedTrace G ambient Z scale rate P) (hSym : Symmetric G)
    (hZ : ∀ a ∈ Z, (ambient.filter fun x => G a x).card ≤ D)
    (hExp : 2 * (rate * P.card) ≤ scale * (arcs G P (ambient \ P)).card) :
    rate * P.card ≤ scale * (D * Z.card) := by
  obtain ⟨b, ht, hb⟩ := bounded_trace_budget G ambient Z h
  have hh := Nat.mul_le_mul_left scale (trace_original_cut G ambient Z ht hSym hZ)
  rw [Nat.mul_add] at hh
  omega

def remaining (P : Finset V) : Finset V := ambient \ (Z ∪ P)

theorem remaining_peel (P U : Finset V) :
    remaining ambient Z (P ∪ U) = remaining ambient Z P \ U := by
  ext x
  simp only [remaining, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- Finite existence of an induced robust core, represented by the ambient
set with the initially deleted and newly peeled sets removed.  The hypothesis
on original sets up to two-thirds captures the usual expansion interpolation.
The smallness hypothesis ensures no peel can jump outside that regime. -/
theorem find_core {scale rate D : Nat} (hSym : Symmetric G) (hRate : 0 < rate)
    (hZ : ∀ a ∈ Z, (ambient.filter fun x => G a x).card ≤ D)
    (hSmall : 6 * (scale * (D * Z.card)) ≤ rate * ambient.card)
    (hExp : ∀ P ⊆ ambient, 3 * P.card ≤ 2 * ambient.card →
       2 * (rate * P.card) ≤ scale * (arcs G P (ambient \ P)).card) :
    ∃ P : Finset V, BoundedTrace G ambient Z scale rate P ∧ Disjoint Z P ∧
       rate * P.card ≤ scale * (D * Z.card) ∧
       ∀ U ⊆ remaining ambient Z P, 2 * U.card ≤ (remaining ambient Z P).card →
         rate * U.card ≤ scale * (arcs G U (remaining ambient Z P \ U)).card := by
  classical
  let Finish := ∃ P : Finset V, BoundedTrace G ambient Z scale rate P ∧ Disjoint Z P ∧
       rate * P.card ≤ scale * (D * Z.card) ∧
       ∀ U ⊆ remaining ambient Z P, 2 * U.card ≤ (remaining ambient Z P).card →
         rate * U.card ≤ scale * (arcs G U (remaining ambient Z P \ U)).card
  suffices go : ∀ (m : Nat) (P : Finset V), (remaining ambient Z P).card = m →
      (BoundedTrace G ambient Z scale rate P) → Disjoint Z P →
      rate * P.card ≤ scale * (D * Z.card) → Finish by
    exact go _ ∅ rfl .start (by simp) (by simp)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P hm htr hzP hBudget
    by_cases hf : ∀ U ⊆ remaining ambient Z P, 2 * U.card ≤ (remaining ambient Z P).card →
        rate * U.card ≤ scale * (arcs G U (remaining ambient Z P \ U)).card
    · exact ⟨P,htr,hzP,hBudget,hf⟩
    · push_neg at hf
      obtain ⟨U,hsub,hhalf,hbad⟩ := hf
      have hU : U ⊆ ambient := hsub.trans Finset.sdiff_subset
      have hdisjP : Disjoint P U := Finset.disjoint_left.mpr (by
        intro x hx hxu
        exact (Finset.mem_sdiff.mp (hsub hxu)).2 (Finset.mem_union_right _ hx))
      have hdisjZ : Disjoint Z U := Finset.disjoint_left.mpr (by
        intro x hx hxu
        exact (Finset.mem_sdiff.mp (hsub hxu)).2 (Finset.mem_union_left _ hx))
      have htr' : BoundedTrace G ambient Z scale rate (P ∪ U) := by
        apply BoundedTrace.peel htr hU hdisjP
        rw [show ambient \ (Z ∪ (P ∪ U)) = remaining ambient Z P \ U from remaining_peel _ _ _ _]
        exact Nat.le_of_lt hbad
      have hP : P ⊆ ambient := by
        obtain ⟨b, ht, _⟩ := bounded_trace_budget G ambient Z htr
        exact trace_subset G ambient Z ht
      have hsix : 6 * P.card ≤ ambient.card := by
        apply Nat.le_of_mul_le_mul_left _ hRate
        calc
          rate * (6*P.card) = 6*(rate*P.card) := by ac_rfl
          _ ≤ 6*(scale*(D*Z.card)) := Nat.mul_le_mul_left _ hBudget
          _ ≤ rate * ambient.card := hSmall
      have hr : (remaining ambient Z P).card ≤ ambient.card := Finset.card_le_card Finset.sdiff_subset
      have hpU : 3 * (P ∪ U).card ≤ 2 * ambient.card := by
        rw [Finset.card_union_of_disjoint hdisjP]
        omega
      have hBudget' := peeled_mass G ambient Z htr' hSym hZ (hExp _ (Finset.union_subset hP hU) hpU)
      have hpos : 0 < U.card := by
        by_contra hh
        have he : U.card = 0 := by omega
        rw [he,Nat.mul_zero] at hbad
        omega
      have hLt : (remaining ambient Z (P ∪ U)).card < m := by
        rw [remaining_peel, Finset.card_sdiff_of_subset hsub, hm]
        have hle := Finset.card_le_card hsub
        omega
      exact ih _ hLt _ rfl htr' (Finset.disjoint_union_right.mpr ⟨hzP,hdisjZ⟩) hBudget'

/-- Start directly from expansion on sets through half of the original graph.
The output retains a quarter of that scaled rate. -/
theorem find_core_half {scale rate D : Nat} (hSym : Symmetric G) (hRate : 0 < rate)
    (hZ : ∀ a ∈ Z, (ambient.filter fun x => G a x).card ≤ D)
    (hSmall : 6 * (scale * (D * Z.card)) ≤ rate * ambient.card)
    (hExp : ∀ P ⊆ ambient, 2 * P.card ≤ ambient.card →
       4 * (rate * P.card) ≤ scale * (arcs G P (ambient \ P)).card) :
    ∃ P : Finset V, BoundedTrace G ambient Z scale rate P ∧ Disjoint Z P ∧
       rate * P.card ≤ scale * (D * Z.card) ∧
       ∀ U ⊆ remaining ambient Z P, 2 * U.card ≤ (remaining ambient Z P).card →
         rate * U.card ≤ scale * (arcs G U (remaining ambient Z P \ U)).card := by
  apply find_core G ambient Z hSym hRate hZ hSmall
  intro P hP h23
  by_cases hh : 2 * P.card ≤ ambient.card
  · have hh' := hExp P hP hh
    omega
  · let Q := ambient \ P
    have hQ : Q ⊆ ambient := Finset.sdiff_subset
    have hQcard : Q.card = ambient.card - P.card := Finset.card_sdiff_of_subset hP
    have hPcard := Finset.card_le_card hP
    have hK : P.card ≤ 2 * Q.card := by omega
    have h2 : 2 * Q.card ≤ ambient.card := by omega
    have hcompl : ambient \ Q = P := by
      ext x
      simp only [Q, Finset.mem_sdiff]
      constructor
      · intro hx
        tauto
      · intro hx
        have ha := hP hx
        tauto
    have hgoal := hExp Q hQ h2
    rw [hcompl, card_arcs_reverse G hSym Q P] at hgoal
    change 4 * (rate * Q.card) ≤ scale * (arcs G P (ambient \ P)).card at hgoal
    have hmul := Nat.mul_le_mul_left rate hK
    rw [← Nat.mul_assoc, Nat.mul_comm rate 2, Nat.mul_assoc] at hmul
    omega

#print axioms trace_budget
#print axioms trace_original_cut
end BufferedPruning

#print axioms BufferedPruning.peeled_mass

#print axioms BufferedPruning.find_core
#print axioms BufferedPruning.find_core_half

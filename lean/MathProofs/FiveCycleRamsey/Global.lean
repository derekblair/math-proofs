import MathProofs.FiveCycleRamsey.BallLedger
import MathProofs.FiveCycleRamsey.Delete
import MathProofs.FiveCycleRamsey.P4Edge
import MathProofs.FiveCycleRamsey.BoundArithmetic

open Finset
open scoped BigOperators
namespace C5Radius

universe u

theorem induce_fiveFree {V : Type u} {G : SimpleGraph V} (h : FiveFree G) (R : Set V) :
    FiveFree (G.induce R) := by
  intro r a x y b ra ax xy yb br rx ry ay ab xb
  exact h r a x y b ra ax xy yb br
    (fun e => rx (Subtype.ext e)) (fun e => ry (Subtype.ext e))
    (fun e => ay (Subtype.ext e)) (fun e => ab (Subtype.ext e))
    (fun e => xb (Subtype.ext e))

private theorem layerA_sep_rest {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    ∀ x ∈ layerA G r, ∀ y ∈ univ \ (layerA G r ∪ layerB G r), ¬ G.Adj x y := by
  intro x hx y hy e
  have rx := (memA G r x).mp hx
  have yn := (mem_sdiff.mp hy).2
  by_cases yr : y = r
  · exact yn (mem_union.mpr (Or.inr ((memB G r y).mpr (Or.inl yr))))
  by_cases ry : G.Adj r y
  · exact yn (mem_union.mpr (Or.inl ((memA G r y).mpr ry)))
  exact yn (mem_union.mpr (Or.inr ((memB G r y).mpr (Or.inr ⟨yr, ry, x, rx, e⟩))))

private theorem layerA_noP4 {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hf : FiveFree G) (r : V) :
    NoP4 (G.induce (layerA G r : Set V)) := by
  intro x y z w xy yz zw xz xw yw
  exact hf r x y z w ((memA G r x).mp x.property) xy yz zw
    (((memA G r w).mp w.property).symm)
    (((memA G r y).mp y.property).ne) (((memA G r z).mp z.property).ne)
    (fun e => xz (Subtype.ext e)) (fun e => xw (Subtype.ext e))
    (fun e => yw (Subtype.ext e))

private theorem sharp_step_nat (a d b m t : ℕ)
    (hba_nat : d + 3 * b ≤ 3 * a)
    (ht : t ≤ 6 * b ^ 2)
    (hm : (m : ℚ) ≤ (t : ℚ) + (d : ℚ) * (4 * (a : ℚ) - (d : ℚ)) + (d : ℚ)) :
    m ≤ 6 * a ^ 2 := by
  have hba : (b : ℚ) ≤ (a : ℚ) - (d : ℚ) / 3 := by
    have H : (d : ℚ) + 3 * (b : ℚ) ≤ 3 * (a : ℚ) := by exact_mod_cast hba_nat
    linarith
  have htq : (t : ℚ) ≤ 6 * (b : ℚ) ^ 2 := by exact_mod_cast ht
  have done : (m : ℚ) ≤ 6 * (a : ℚ) ^ 2 := by
    by_cases hd : 3 ≤ d
    · exact FiveCycleBound.step_sharp (a : ℚ) (d : ℚ) (b : ℚ) (m : ℚ) (t : ℚ)
        (by exact_mod_cast hd) (by positivity) hba htq hm
    by_cases dz : d = 0
    · have bb : (b : ℚ) ≤ a := by simpa [dz] using hba
      have hh := mul_nonneg (sub_nonneg.mpr bb)
        (show (0 : ℚ) ≤ (a : ℚ) + b by positivity)
      simp only [dz, Nat.cast_zero, zero_mul, add_zero] at hm
      nlinarith only [hm, htq, hh]
    have dec : b + 1 ≤ a := by omega
    have bdec : (b : ℚ) + 1 ≤ (a : ℚ) := by exact_mod_cast dec
    have al : (1 : ℚ) ≤ a := by linarith
    have hh := mul_nonneg (show 0 ≤ (a : ℚ) - 1 - b by linarith)
      (show 0 ≤ (a : ℚ) - 1 + b by linarith)
    have ds : d = 1 ∨ d = 2 := by omega
    rcases ds with h | h <;> rw [h] at hm <;>
      norm_num only [Nat.cast_one, Nat.cast_ofNat] at hm <;>
      nlinarith only [hm, htq, hh, al]
  exact_mod_cast done

private theorem global_step_nonempty {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (hf : FiveFree G)
    (IH : ∀ (R : Finset V), Fintype.card ↑(R : Set V) < Fintype.card V →
      5 * (G.induce (R : Set V)).edgeFinset.card ≤
        27 * (G.induce (R : Set V)).indepNum ^ 2 + 15 * (G.induce (R : Set V)).indepNum ∧
      (G.induce (R : Set V)).edgeFinset.card ≤ 6 * (G.induce (R : Set V)).indepNum ^ 2) :
    5 * G.edgeFinset.card ≤ 27 * G.indepNum ^ 2 + 15 * G.indepNum ∧
    G.edgeFinset.card ≤ 6 * G.indepNum ^ 2 := by
  classical
  obtain ⟨r, hr⟩ := G.exists_maximal_degree_vertex
  let A := layerA G r
  let B := layerB G r
  let R := univ \ (A ∪ B)
  let U := G.induce (A : Set V)
  let W := G.induce (R : Set V)
  let a := G.indepNum
  let d := G.degree r
  let b := W.indepNum
  have Sep := layerA_sep_rest G r
  have dis : Disjoint A R := disjoint_left.mpr fun x hx hR =>
    (mem_sdiff.mp hR).2 (mem_union.mpr (Or.inl hx))
  have cover : ∀ v, v ∈ B ∨ v ∈ A ∨ v ∈ R := by
    intro v
    by_cases hb : v ∈ B
    · exact Or.inl hb
    by_cases ha : v ∈ A
    · exact Or.inr (Or.inl ha)
    exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim ha hb⟩))
  have Aeq : A = G.neighborFinset r := by
    ext x
    simp [A]
  have Ad : A.card = d := by rw [Aeq, G.card_neighborFinset_eq_degree]
  have Ae : U.edgeFinset.card ≤ d := by
    have aa : Fintype.card ↑A = A.card := Fintype.card_coe A
    exact (p4_edges_le U (layerA_noP4 G hf r)).trans_eq (aa.trans Ad)
  have A3 : d ≤ 3 * U.indepNum := by
    rw [← Ad]
    apply colored_induced_card G
    exact SimpleGraph.Coloring.mk (fun x => colorA G r x)
      (fun {x y} e => colorA_valid G hf r x.property y.property e)
  have bA : U.indepNum + b ≤ a := separated_indep G dis Sep
  have Ra : Fintype.card ↑(R : Set V) < Fintype.card V := by
    change Fintype.card ↥R < Fintype.card V
    rw [Fintype.card_coe R, ← card_univ]
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, ?_⟩
    intro e
    have rr : r ∈ B := (memB G r r).mpr (Or.inl rfl)
    have rn : r ∉ R := fun h => (mem_sdiff.mp h).2 (mem_union.mpr (Or.inr rr))
    exact rn (e.symm ▸ mem_univ _)
  have ih := IH R Ra
  have charge := split_edge_charge G A B R cover Sep
  have db : (∑ x ∈ B, G.degree x) ≤ d * B.card := by
    calc
      _ ≤ ∑ _x ∈ B, d := sum_le_sum fun x _ => by
        rw [show d = G.maxDegree from hr.symm]
        exact G.degree_le_maxDegree x
      _ = _ := by simp [mul_comm]
  obtain ⟨Bthree, Bfour⟩ := ball_charge G hf r
  have Bfour' : B.card + d ≤ 4 * a := by simpa [B, A, ← Ad] using Bfour
  have hba_nat : d + 3 * b ≤ 3 * a := by omega
  have hba : (b : ℚ) ≤ (a : ℚ) - (d : ℚ) / 3 := by
    have H : (d : ℚ) + 3 * (b : ℚ) ≤ 3 * (a : ℚ) := by exact_mod_cast hba_nat
    linarith
  have hB : (B.card : ℚ) ≤ min (3 * (a : ℚ)) (4 * (a : ℚ) - (d : ℚ)) := by
    have H1 : (B.card : ℚ) ≤ 3 * (a : ℚ) := by exact_mod_cast Bthree
    have H2 : (B.card : ℚ) + (d : ℚ) ≤ 4 * (a : ℚ) := by exact_mod_cast Bfour'
    exact le_min H1 (by linarith)
  have ht : 5 * (W.edgeFinset.card : ℚ) ≤ 27 * (b : ℚ) ^ 2 + 15 * (b : ℚ) := by
    exact_mod_cast ih.1
  have hmn : G.edgeFinset.card ≤ W.edgeFinset.card + d * B.card + d := by
    change G.edgeFinset.card ≤ U.edgeFinset.card + W.edgeFinset.card + _ at charge
    omega
  have hm : (G.edgeFinset.card : ℚ) ≤ (W.edgeFinset.card : ℚ) +
      (d : ℚ) * min (3 * (a : ℚ)) (4 * (a : ℚ) - (d : ℚ)) + (d : ℚ) := by
    have h0 : (G.edgeFinset.card : ℚ) ≤ (W.edgeFinset.card : ℚ) +
      (d : ℚ) * (B.card : ℚ) + (d : ℚ) := by exact_mod_cast hmn
    have h1 := mul_le_mul_of_nonneg_left hB (show 0 ≤ (d : ℚ) by positivity)
    linarith
  have final := FiveCycleBound.step_asymptotic (a : ℚ) (d : ℚ) (b : ℚ)
    (G.edgeFinset.card : ℚ) (W.edgeFinset.card : ℚ)
    (by positivity) (by positivity) hba ht hm
  refine ⟨by exact_mod_cast final, ?_⟩
  have hm6 : (G.edgeFinset.card : ℚ) ≤ (W.edgeFinset.card : ℚ) +
      (d : ℚ) * (4 * (a : ℚ) - (d : ℚ)) + (d : ℚ) :=
    hm.trans (by
      have hh := mul_le_mul_of_nonneg_left
        (min_le_right (3 * (a : ℚ)) (4 * (a : ℚ) - (d : ℚ)))
        (by positivity : 0 ≤ (d : ℚ))
      linarith)
  exact sharp_step_nat a d b G.edgeFinset.card W.edgeFinset.card hba_nat ih.2 hm6

theorem global_by_size (N : Nat) :
    ∀ (V : Type u) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = N → FiveFree G →
      5 * G.edgeFinset.card ≤ 27 * G.indepNum ^ 2 + 15 * G.indepNum ∧
      G.edgeFinset.card ≤ 6 * G.indepNum ^ 2 := by
  induction N using Nat.strong_induction_on with
  | h N IH =>
    intro V _ _ G _ cardN hf
    classical
    by_cases hv : Nonempty V
    · let := hv
      refine global_step_nonempty G hf fun R hR => ?_
      rw [cardN] at hR
      exact IH _ hR (↑(R : Set V)) (G.induce (R : Set V)) rfl (induce_fiveFree hf _)
    · have : IsEmpty V := not_nonempty_iff.mp hv
      have zz : G.edgeFinset.card = 0 := by
        have H := G.sum_degrees_eq_twice_card_edges
        rw [show (univ : Finset V) = ∅ by ext x; exact isEmptyElim x] at H
        simp only [sum_empty] at H
        omega
      simp [zz]

theorem c5free_global [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ (v : V) (p : G.Walk v v), p.length = 5 → ¬ p.IsCycle) :
    5 * G.edgeFinset.card ≤ 27 * G.indepNum ^ 2 + 15 * G.indepNum :=
  (global_by_size (Fintype.card V) V G rfl (fiveFree_of_no_walk G h)).1

theorem global_fiveFree (W : Type u) [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (h : FiveFree G) :
    5 * G.edgeFinset.card ≤ 27 * G.indepNum ^ 2 + 15 * G.indepNum := by
  let o := Fintype.equivFin W
  let : LinearOrder W := LinearOrder.lift' o o.injective
  exact (global_by_size (Fintype.card W) W G rfl h).1

theorem c5free_sharp_six {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ (v : V) (p : G.Walk v v), p.length = 5 → ¬ p.IsCycle) :
    G.edgeFinset.card ≤ 6 * G.indepNum ^ 2 := by
  let o := Fintype.equivFin V
  let : LinearOrder V := LinearOrder.lift' o o.injective
  exact (global_by_size (Fintype.card V) V G rfl (fiveFree_of_no_walk G h)).2

theorem c5free_finite_global {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : ∀ (v : V) (p : G.Walk v v), p.length = 5 → ¬ p.IsCycle) :
    5 * Nat.card G.edgeSet ≤ 27 * G.indepNum ^ 2 + 15 * G.indepNum := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let o := Fintype.equivFin V
  let : LinearOrder V := LinearOrder.lift' o o.injective
  simpa [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset] using c5free_global G h

theorem c5free_finite_sharp_six {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : ∀ (v : V) (p : G.Walk v v), p.length = 5 → ¬ p.IsCycle) :
    Nat.card G.edgeSet ≤ 6 * G.indepNum ^ 2 := by
  classical
  let : Fintype V := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset] using c5free_sharp_six G h

end C5Radius

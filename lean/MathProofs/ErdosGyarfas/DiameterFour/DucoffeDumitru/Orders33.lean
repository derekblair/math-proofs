import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Search
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Coverage
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.DegreeBounds

/-!
# The Erdős–Gyárfás conjecture through order 33

The twelve roots at order 33 and the higher-degree exclusions in DegreeBounds
cover every maximum degree and matching size.
Isolated padding makes the same search apply to all smaller positive orders.
This proves the graph statement directly and supplies the Table 1 obligations
through order 33, including both alternatives at orders 31, 32 and 33.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

open SimpleGraph

universe u

theorem IsMinCounterexample.thirtyfour_le_card {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G) :
    34 ≤ Fintype.card V := by
  by_contra h
  exact Symmetric.exclude_minimal covered33 hG (by omega)

/-- No diameter, connectedness or degree-profile assumption. -/
theorem hasDyadicCycle_of_le_33 {V : Type u} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hle : Fintype.card V ≤ 33) : HasDyadicCycle G :=
  Symmetric.hasDyadicCycle_of_covered covered33 hmin hle

/-- Use the filter retaining every graph. Any extra constraints are immaterial here. -/
private theorem refuted_of_degree {n : ℕ} (hn : 0 < n) (hle : n ≤ 33)
    {P : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Prop}
    (hmin : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], P G → CondD G) :
    SMSRefuted n P := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun _ _ => True, fun _ _ _ => trivial, ?_⟩
  intro G _ _ hP hno
  exact (avoidsRealizableDyadicCycles_iff_not_hasDyadicCycle G).mp hno
    (hasDyadicCycle_of_le_33 (hmin G hP) (by rwa [Fintype.card_fin]))

theorem smsRefuted_E0_of_le_33 {n : ℕ} (hn : 0 < n) (hle : n ≤ 33) :
    SMSRefuted n (fun G _ => SatE0 G) :=
  refuted_of_degree hn hle (fun _ _ h => h)

theorem smsRefuted_E1_of_le_33 {n : ℕ} (hn : 0 < n) (hle : n ≤ 33) :
    SMSRefuted n (fun G _ => SatE1 G) :=
  refuted_of_degree hn hle (fun _ _ h => h.1)

theorem smsRefuted_E2_of_le_33 {n : ℕ} (hn : 0 < n) (hle : n ≤ 33) :
    SMSRefuted n (fun G _ => SatE2 G) :=
  refuted_of_degree hn hle (fun _ _ h => h.1)

namespace TableOne

theorem refutation_e0_of_le_33 {n : ℕ} (hn : 0 < n) (hle : n ≤ 33) :
    Refutation (e0 n) :=
  refutation_e0.mpr (smsRefuted_E0_of_le_33 hn hle)

theorem refutation_e1_of_le_33 {n : ℕ} (hn : 0 < n) (hle : n ≤ 33) :
    Refutation (e1 n) :=
  refutation_e1.mpr (smsRefuted_E1_of_le_33 hn hle)

theorem refutation_e2_of_le_33 {n : ℕ} (hn : 3 ≤ n) (hle : n ≤ 33) :
    Refutation (e2 n) :=
  (refutation_e2 hn).mpr (smsRefuted_E2_of_le_33 (by omega) hle)

end TableOne

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

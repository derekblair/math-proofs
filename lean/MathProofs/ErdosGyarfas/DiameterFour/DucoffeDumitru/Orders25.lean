import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Section5
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Coverage
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Orders25.All

/-!
# The Erdős–Gyárfás conjecture through order 25

The same 29 rooted cases apply to every smaller order, via padding by isolated vertices.
The proof uses the local symmetry checker, independently of the counts in Table 1.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

open SimpleGraph

universe u

theorem IsMinCounterexample.twentysix_le_card {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G) :
    26 ≤ Fintype.card V := by
  by_contra h
  exact Symmetric.exclude_minimal Symmetric.Orders25.covered hG (by omega)

/-- No diameter, connectedness or degree-profile assumption. -/
theorem hasDyadicCycle_of_le_25 {V : Type u} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hle : Fintype.card V ≤ 25) : HasDyadicCycle G :=
  Symmetric.hasDyadicCycle_of_covered Symmetric.Orders25.covered hmin hle

/-- A semantic zero-count for E₀ on each positive order through 25. Even the filter
retaining every labelled graph has no solution. -/
theorem smsRefuted_E0_of_le_25 {n : ℕ} (hn : 0 < n) (hle : n ≤ 25) :
    SMSRefuted n (fun G _ => SatE0 G) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun _ _ => True, fun _ _ _ => trivial, ?_⟩
  intro G _ _ hD hno
  exact (avoidsRealizableDyadicCycles_iff_not_hasDyadicCycle G).mp hno
    (hasDyadicCycle_of_le_25 hD (by rwa [Fintype.card_fin]))

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

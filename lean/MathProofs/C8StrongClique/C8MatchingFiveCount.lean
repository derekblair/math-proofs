import MathProofs.C8StrongClique.C8MatchingFiveAssemble
import MathProofs.C8StrongClique.C8MatchingFiveDualA
import MathProofs.C8StrongClique.C8MatchingFiveDualB
import MathProofs.C8StrongClique.C8MatchingFiveRows31And54
import MathProofs.C8StrongClique.C8MatchingFiveCharge295
import MathProofs.C8StrongClique.C8MatchingFiveChart467
import MathProofs.C8StrongClique.C8MatchingFiveHairyChart

namespace C8Skeleton
open C8Skeleton.Ports
open C8Skeleton.ContactMask
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem exception_five_closed {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8) :
    ExceptionFive G H Δ := by
  intro j hj c amb pair cover lo hi
  have converted (h : H.edgeFinset.card ≤ capTarget Δ) :
      (7 ≤ Δ → H.edgeFinset.card ≤ 7*Δ-21) ∧
      (Δ = 6 → H.edgeFinset.card ≤ 23) := by
    unfold capTarget at h
    constructor
    · intro d7
      simpa [show Δ ≠ 6 by omega] using h
    · intro d6
      simpa [d6] using h
  apply converted
  change j ∈ ([0,1,31,54,94,105,248,258,295,464,466,467,468,469] : List Nat) at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- chart 0
    exact row0_hairy_upper G H c amb pair sub strong cover free Δ cap lo
  · -- chart 1
    interval_cases Δ
    · exact types_1_17_table_upper G H c amb pair sub strong cover free
        ⟨6,340,16⟩ (by decide +kernel) cap
    · exact types_1_17_table_upper G H c amb pair sub strong cover free
        ⟨7,341,16⟩ (by decide +kernel) cap
    · exact types_1_17_table_upper G H c amb pair sub strong cover free
        ⟨8,341,16⟩ (by decide +kernel) cap
    · exact types_1_17_table_upper G H c amb pair sub strong cover free
        ⟨9,349,0⟩ (by decide +kernel) cap
    · exact types_1_17_table_upper G H c amb pair sub strong cover free
        ⟨10,349,0⟩ (by decide +kernel) cap
    · exact types_1_17_table_upper G H c amb pair sub strong cover free
        ⟨11,349,0⟩ (by decide +kernel) cap
    · exact types_1_17_table_upper G H c amb pair sub strong cover free
        ⟨12,349,0⟩ (by decide +kernel) cap
    · exact types_1_17_table_upper G H c amb pair sub strong cover free
        ⟨13,349,0⟩ (by decide +kernel) cap
    · exact types_1_17_table_upper G H c amb pair sub strong cover free
        ⟨14,349,0⟩ (by decide +kernel) cap
    · exact types_1_17_table_upper G H c amb pair sub strong cover free
        ⟨15,349,0⟩ (by decide +kernel) cap
    · exact types_1_17_table_upper G H c amb pair sub strong cover free
        ⟨16,349,0⟩ (by decide +kernel) cap
    · exact types_1_17_table_upper G H c amb pair sub strong cover free
        ⟨17,349,0⟩ (by decide +kernel) cap
  · -- chart 31
    by_cases h6 : Δ = 6
    · have bad := (Pointwise.rowCount_le_degree (k := 5) G c amb 0).trans (cap (c 0))
      have check : 7 ≤ rowCount (k := 5) supportBank5[31]! 0 := by decide +kernel
      omega
    · simpa [capTarget,h6] using
        (row31_ge7_upper G H c amb pair sub strong cover free Δ (by omega) hi cap)
  · -- chart 54
    by_cases h6 : Δ = 6
    · have bad := (Pointwise.rowCount_le_degree (k := 5) G c amb 0).trans (cap (c 0))
      have check : 7 ≤ rowCount (k := 5) supportBank5[54]! 0 := by decide +kernel
      omega
    · simpa [capTarget,h6] using
        (row54_ge7_upper G H c amb pair sub strong cover free Δ (by omega) hi cap)
  · -- chart 94
    interval_cases Δ
    · exact types_94_17_table_upper G H c amb pair sub strong cover free
        ⟨6,332,0⟩ (by decide +kernel) cap
    · exact types_94_17_table_upper G H c amb pair sub strong cover free
        ⟨7,341,64⟩ (by decide +kernel) cap
    · exact types_94_17_table_upper G H c amb pair sub strong cover free
        ⟨8,349,0⟩ (by decide +kernel) cap
    · exact types_94_17_table_upper G H c amb pair sub strong cover free
        ⟨9,349,0⟩ (by decide +kernel) cap
    · exact types_94_17_table_upper G H c amb pair sub strong cover free
        ⟨10,349,0⟩ (by decide +kernel) cap
    · exact types_94_17_table_upper G H c amb pair sub strong cover free
        ⟨11,349,0⟩ (by decide +kernel) cap
    · exact types_94_17_table_upper G H c amb pair sub strong cover free
        ⟨12,349,0⟩ (by decide +kernel) cap
    · exact types_94_17_table_upper G H c amb pair sub strong cover free
        ⟨13,349,0⟩ (by decide +kernel) cap
    · exact types_94_17_table_upper G H c amb pair sub strong cover free
        ⟨14,349,0⟩ (by decide +kernel) cap
    · exact types_94_17_table_upper G H c amb pair sub strong cover free
        ⟨15,349,0⟩ (by decide +kernel) cap
    · exact types_94_17_table_upper G H c amb pair sub strong cover free
        ⟨16,349,0⟩ (by decide +kernel) cap
    · exact types_94_17_table_upper G H c amb pair sub strong cover free
        ⟨17,349,0⟩ (by decide +kernel) cap
  · -- chart 105
    interval_cases Δ
    · exact types_105_17_table_upper G H c amb pair sub strong cover free
        ⟨6,341,1⟩ (by decide +kernel) cap
    · exact types_105_17_table_upper G H c amb pair sub strong cover free
        ⟨7,341,1⟩ (by decide +kernel) cap
    · exact types_105_17_table_upper G H c amb pair sub strong cover free
        ⟨8,341,1⟩ (by decide +kernel) cap
    · exact types_105_17_table_upper G H c amb pair sub strong cover free
        ⟨9,341,1⟩ (by decide +kernel) cap
    · exact types_105_17_table_upper G H c amb pair sub strong cover free
        ⟨10,853,0⟩ (by decide +kernel) cap
    · exact types_105_17_table_upper G H c amb pair sub strong cover free
        ⟨11,853,0⟩ (by decide +kernel) cap
    · exact types_105_17_table_upper G H c amb pair sub strong cover free
        ⟨12,853,0⟩ (by decide +kernel) cap
    · exact types_105_17_table_upper G H c amb pair sub strong cover free
        ⟨13,853,0⟩ (by decide +kernel) cap
    · exact types_105_17_table_upper G H c amb pair sub strong cover free
        ⟨14,853,0⟩ (by decide +kernel) cap
    · exact types_105_17_table_upper G H c amb pair sub strong cover free
        ⟨15,853,0⟩ (by decide +kernel) cap
    · exact types_105_17_table_upper G H c amb pair sub strong cover free
        ⟨16,853,0⟩ (by decide +kernel) cap
    · exact types_105_17_table_upper G H c amb pair sub strong cover free
        ⟨17,853,0⟩ (by decide +kernel) cap
  · -- chart 248
    interval_cases Δ
    · exact types_248_17_table_upper G H c amb pair sub strong cover free
        ⟨6,340,4⟩ (by decide +kernel) cap
    · exact types_248_17_table_upper G H c amb pair sub strong cover free
        ⟨7,341,4⟩ (by decide +kernel) cap
    · exact types_248_17_table_upper G H c amb pair sub strong cover free
        ⟨8,341,4⟩ (by decide +kernel) cap
    · exact types_248_17_table_upper G H c amb pair sub strong cover free
        ⟨9,853,0⟩ (by decide +kernel) cap
    · exact types_248_17_table_upper G H c amb pair sub strong cover free
        ⟨10,853,0⟩ (by decide +kernel) cap
    · exact types_248_17_table_upper G H c amb pair sub strong cover free
        ⟨11,853,0⟩ (by decide +kernel) cap
    · exact types_248_17_table_upper G H c amb pair sub strong cover free
        ⟨12,853,0⟩ (by decide +kernel) cap
    · exact types_248_17_table_upper G H c amb pair sub strong cover free
        ⟨13,853,0⟩ (by decide +kernel) cap
    · exact types_248_17_table_upper G H c amb pair sub strong cover free
        ⟨14,853,0⟩ (by decide +kernel) cap
    · exact types_248_17_table_upper G H c amb pair sub strong cover free
        ⟨15,853,0⟩ (by decide +kernel) cap
    · exact types_248_17_table_upper G H c amb pair sub strong cover free
        ⟨16,853,0⟩ (by decide +kernel) cap
    · exact types_248_17_table_upper G H c amb pair sub strong cover free
        ⟨17,853,0⟩ (by decide +kernel) cap
  · -- chart 258
    interval_cases Δ
    · exact types_258_17_table_upper G H c amb pair sub strong cover free
        ⟨6,848,0⟩ (by decide +kernel) cap
    · exact types_258_17_table_upper G H c amb pair sub strong cover free
        ⟨7,341,16⟩ (by decide +kernel) cap
    · exact types_258_17_table_upper G H c amb pair sub strong cover free
        ⟨8,853,0⟩ (by decide +kernel) cap
    · exact types_258_17_table_upper G H c amb pair sub strong cover free
        ⟨9,853,0⟩ (by decide +kernel) cap
    · exact types_258_17_table_upper G H c amb pair sub strong cover free
        ⟨10,853,0⟩ (by decide +kernel) cap
    · exact types_258_17_table_upper G H c amb pair sub strong cover free
        ⟨11,853,0⟩ (by decide +kernel) cap
    · exact types_258_17_table_upper G H c amb pair sub strong cover free
        ⟨12,853,0⟩ (by decide +kernel) cap
    · exact types_258_17_table_upper G H c amb pair sub strong cover free
        ⟨13,853,0⟩ (by decide +kernel) cap
    · exact types_258_17_table_upper G H c amb pair sub strong cover free
        ⟨14,853,0⟩ (by decide +kernel) cap
    · exact types_258_17_table_upper G H c amb pair sub strong cover free
        ⟨15,853,0⟩ (by decide +kernel) cap
    · exact types_258_17_table_upper G H c amb pair sub strong cover free
        ⟨16,853,0⟩ (by decide +kernel) cap
    · exact types_258_17_table_upper G H c amb pair sub strong cover free
        ⟨17,853,0⟩ (by decide +kernel) cap
  · -- chart 295
    interval_cases Δ
    · exact types_295_17_table_upper G H c amb pair sub strong cover free
        ⟨6,341,1⟩ (by decide +kernel) cap
    · have h := row295_cap7_upper G H c amb pair sub strong cover free cap
      have hh : capTarget 7 = 28 := by decide +kernel
      rw [hh]
      exact h.trans (by decide)
    · exact types_295_17_table_upper G H c amb pair sub strong cover free
        ⟨8,341,1⟩ (by decide +kernel) cap
    · exact types_295_17_table_upper G H c amb pair sub strong cover free
        ⟨9,341,1⟩ (by decide +kernel) cap
    · exact types_295_17_table_upper G H c amb pair sub strong cover free
        ⟨10,853,0⟩ (by decide +kernel) cap
    · exact types_295_17_table_upper G H c amb pair sub strong cover free
        ⟨11,853,0⟩ (by decide +kernel) cap
    · exact types_295_17_table_upper G H c amb pair sub strong cover free
        ⟨12,853,0⟩ (by decide +kernel) cap
    · exact types_295_17_table_upper G H c amb pair sub strong cover free
        ⟨13,853,0⟩ (by decide +kernel) cap
    · exact types_295_17_table_upper G H c amb pair sub strong cover free
        ⟨14,853,0⟩ (by decide +kernel) cap
    · exact types_295_17_table_upper G H c amb pair sub strong cover free
        ⟨15,853,0⟩ (by decide +kernel) cap
    · exact types_295_17_table_upper G H c amb pair sub strong cover free
        ⟨16,853,0⟩ (by decide +kernel) cap
    · exact types_295_17_table_upper G H c amb pair sub strong cover free
        ⟨17,853,0⟩ (by decide +kernel) cap
  · -- chart 464
    interval_cases Δ
    · exact types_464_17_table_upper G H c amb pair sub strong cover free
        ⟨6,293,1⟩ (by decide +kernel) cap
    · exact types_464_17_table_upper G H c amb pair sub strong cover free
        ⟨7,293,1⟩ (by decide +kernel) cap
    · exact types_464_17_table_upper G H c amb pair sub strong cover free
        ⟨8,421,0⟩ (by decide +kernel) cap
    · exact types_464_17_table_upper G H c amb pair sub strong cover free
        ⟨9,421,0⟩ (by decide +kernel) cap
    · exact types_464_17_table_upper G H c amb pair sub strong cover free
        ⟨10,421,0⟩ (by decide +kernel) cap
    · exact types_464_17_table_upper G H c amb pair sub strong cover free
        ⟨11,421,0⟩ (by decide +kernel) cap
    · exact types_464_17_table_upper G H c amb pair sub strong cover free
        ⟨12,421,0⟩ (by decide +kernel) cap
    · exact types_464_17_table_upper G H c amb pair sub strong cover free
        ⟨13,421,0⟩ (by decide +kernel) cap
    · exact types_464_17_table_upper G H c amb pair sub strong cover free
        ⟨14,421,0⟩ (by decide +kernel) cap
    · exact types_464_17_table_upper G H c amb pair sub strong cover free
        ⟨15,421,0⟩ (by decide +kernel) cap
    · exact types_464_17_table_upper G H c amb pair sub strong cover free
        ⟨16,421,0⟩ (by decide +kernel) cap
    · exact types_464_17_table_upper G H c amb pair sub strong cover free
        ⟨17,421,0⟩ (by decide +kernel) cap
  · -- chart 466
    interval_cases Δ
    · exact types_466_17_table_upper G H c amb pair sub strong cover free
        ⟨6,389,128⟩ (by decide +kernel) cap
    · exact types_466_17_table_upper G H c amb pair sub strong cover free
        ⟨7,389,128⟩ (by decide +kernel) cap
    · exact types_466_17_table_upper G H c amb pair sub strong cover free
        ⟨8,421,0⟩ (by decide +kernel) cap
    · exact types_466_17_table_upper G H c amb pair sub strong cover free
        ⟨9,421,0⟩ (by decide +kernel) cap
    · exact types_466_17_table_upper G H c amb pair sub strong cover free
        ⟨10,421,0⟩ (by decide +kernel) cap
    · exact types_466_17_table_upper G H c amb pair sub strong cover free
        ⟨11,421,0⟩ (by decide +kernel) cap
    · exact types_466_17_table_upper G H c amb pair sub strong cover free
        ⟨12,421,0⟩ (by decide +kernel) cap
    · exact types_466_17_table_upper G H c amb pair sub strong cover free
        ⟨13,421,0⟩ (by decide +kernel) cap
    · exact types_466_17_table_upper G H c amb pair sub strong cover free
        ⟨14,421,0⟩ (by decide +kernel) cap
    · exact types_466_17_table_upper G H c amb pair sub strong cover free
        ⟨15,421,0⟩ (by decide +kernel) cap
    · exact types_466_17_table_upper G H c amb pair sub strong cover free
        ⟨16,421,0⟩ (by decide +kernel) cap
    · exact types_466_17_table_upper G H c amb pair sub strong cover free
        ⟨17,421,0⟩ (by decide +kernel) cap
  · -- chart 467
    by_cases low : Δ ≤ 7
    · exact row467_low_upper G H c amb pair sub strong cover free Δ lo low cap
    have lower8 : 8 ≤ Δ := by omega
    interval_cases Δ
    · exact types_467_17_table_upper G H c amb pair sub strong cover free
        ⟨8,421,0⟩ (by decide +kernel) cap
    · exact types_467_17_table_upper G H c amb pair sub strong cover free
        ⟨9,421,0⟩ (by decide +kernel) cap
    · exact types_467_17_table_upper G H c amb pair sub strong cover free
        ⟨10,421,0⟩ (by decide +kernel) cap
    · exact types_467_17_table_upper G H c amb pair sub strong cover free
        ⟨11,421,0⟩ (by decide +kernel) cap
    · exact types_467_17_table_upper G H c amb pair sub strong cover free
        ⟨12,421,0⟩ (by decide +kernel) cap
    · exact types_467_17_table_upper G H c amb pair sub strong cover free
        ⟨13,421,0⟩ (by decide +kernel) cap
    · exact types_467_17_table_upper G H c amb pair sub strong cover free
        ⟨14,421,0⟩ (by decide +kernel) cap
    · exact types_467_17_table_upper G H c amb pair sub strong cover free
        ⟨15,421,0⟩ (by decide +kernel) cap
    · exact types_467_17_table_upper G H c amb pair sub strong cover free
        ⟨16,421,0⟩ (by decide +kernel) cap
    · exact types_467_17_table_upper G H c amb pair sub strong cover free
        ⟨17,421,0⟩ (by decide +kernel) cap
  · -- chart 468
    interval_cases Δ
    · exact types_468_17_table_upper G H c amb pair sub strong cover free
        ⟨6,389,1⟩ (by decide +kernel) cap
    · exact types_468_17_table_upper G H c amb pair sub strong cover free
        ⟨7,389,1⟩ (by decide +kernel) cap
    · exact types_468_17_table_upper G H c amb pair sub strong cover free
        ⟨8,421,0⟩ (by decide +kernel) cap
    · exact types_468_17_table_upper G H c amb pair sub strong cover free
        ⟨9,421,0⟩ (by decide +kernel) cap
    · exact types_468_17_table_upper G H c amb pair sub strong cover free
        ⟨10,421,0⟩ (by decide +kernel) cap
    · exact types_468_17_table_upper G H c amb pair sub strong cover free
        ⟨11,421,0⟩ (by decide +kernel) cap
    · exact types_468_17_table_upper G H c amb pair sub strong cover free
        ⟨12,421,0⟩ (by decide +kernel) cap
    · exact types_468_17_table_upper G H c amb pair sub strong cover free
        ⟨13,421,0⟩ (by decide +kernel) cap
    · exact types_468_17_table_upper G H c amb pair sub strong cover free
        ⟨14,421,0⟩ (by decide +kernel) cap
    · exact types_468_17_table_upper G H c amb pair sub strong cover free
        ⟨15,421,0⟩ (by decide +kernel) cap
    · exact types_468_17_table_upper G H c amb pair sub strong cover free
        ⟨16,421,0⟩ (by decide +kernel) cap
    · exact types_468_17_table_upper G H c amb pair sub strong cover free
        ⟨17,421,0⟩ (by decide +kernel) cap
  · -- chart 469
    interval_cases Δ
    · exact types_469_17_table_upper G H c amb pair sub strong cover free
        ⟨6,293,1⟩ (by decide +kernel) cap
    · exact types_469_17_table_upper G H c amb pair sub strong cover free
        ⟨7,293,1⟩ (by decide +kernel) cap
    · exact types_469_17_table_upper G H c amb pair sub strong cover free
        ⟨8,421,0⟩ (by decide +kernel) cap
    · exact types_469_17_table_upper G H c amb pair sub strong cover free
        ⟨9,421,0⟩ (by decide +kernel) cap
    · exact types_469_17_table_upper G H c amb pair sub strong cover free
        ⟨10,421,0⟩ (by decide +kernel) cap
    · exact types_469_17_table_upper G H c amb pair sub strong cover free
        ⟨11,421,0⟩ (by decide +kernel) cap
    · exact types_469_17_table_upper G H c amb pair sub strong cover free
        ⟨12,421,0⟩ (by decide +kernel) cap
    · exact types_469_17_table_upper G H c amb pair sub strong cover free
        ⟨13,421,0⟩ (by decide +kernel) cap
    · exact types_469_17_table_upper G H c amb pair sub strong cover free
        ⟨14,421,0⟩ (by decide +kernel) cap
    · exact types_469_17_table_upper G H c amb pair sub strong cover free
        ⟨15,421,0⟩ (by decide +kernel) cap
    · exact types_469_17_table_upper G H c amb pair sub strong cover free
        ⟨16,421,0⟩ (by decide +kernel) cap
    · exact types_469_17_table_upper G H c amb pair sub strong cover free
        ⟨17,421,0⟩ (by decide +kernel) cap


theorem matching_five_bounds {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : Fin 5 → Bool → V)
    (injective : Function.Injective (fun p : Fin 5 × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), C8MaxMatching.IsMatching H.Adj N → N.card ≤ 5)
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (Δ : ℕ) (cap : ∀ v, G.degree v ≤ Δ) :
    (7 ≤ Δ → H.edgeFinset.card ≤ 7*Δ-21) ∧
    (Δ = 6 → H.edgeFinset.card ≤ 23) :=
  matching_five_bounds_of_exceptions G H e injective edges maximum sub strong free Δ cap
    (exception_five_closed G H Δ cap sub strong free)

end C8Skeleton

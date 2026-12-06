import C8MatchingFourCheckedShard
import C8MatchingFourAssemble

namespace C8Skeleton.ContactMask
open Finset Ports
set_option maxHeartbeats 2500000

/-- Bounded access to the exact checked row at an atlas index. -/
def FourRowsCovered (b : FourExceptions) (charts : List Graph) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∃ row : PairedRowData,
    charts[i]? = some row.chart ∧ regularRowCheck row = true ∧ fourRowRouted b row = true

theorem fourRowsCovered_shard (t : ChartTree) (valid : t.valid = true)
    (b : FourExceptions) (start stop : Nat) (rs : List PairedRowData)
    (size : stop = start + rs.length) (align : alignFourRows t start rs = true)
    (arith : rs.all regularRowCheck = true)
    (route : rs.all (fourRowRouted b) = true) :
    FourRowsCovered b t.rows start stop := by
  intro i lo hi
  exact checkedFourShard_lookup t valid b start rs align arith route i lo (by simpa only [size] using hi)

theorem fourRowsCovered_join {b : FourExceptions} {charts : List Graph} {lo mid hi : Nat}
    (left : FourRowsCovered b charts lo mid) (right : FourRowsCovered b charts mid hi) :
    FourRowsCovered b charts lo hi := by
  intro i l h
  by_cases t : i < mid
  · exact left i l t
  · exact right i (Nat.le_of_not_gt t) h

/-- There are no search assumptions here except checked finite row coverage,
atlas certificate coverage and the explicitly parameterized exceptional proofs. -/
theorem matching_four_of_verified_rows {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : Fin 4 → Bool → V)
    (inj : Function.Injective (fun p : Fin 4 × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), C8MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (charts : List Graph) (b : FourExceptions)
    (cert : ∀ i : Fin bank4.length, Certifies charts bank4[i.val]! (missingEdges bank4[i.val]!))
    (rows : FourRowsCovered b charts 0 charts.length)
    (excepts : ∀ (g : Graph) (c : Fin 8 ↪ V),
      (∀ i j : Fin 8, adj g i.val j.val = true ↔ G.Adj (c i) (c j)) →
      (∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true))) →
      (∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c) →
      (g ∈ b.six → Δ = 6 → H.edgeFinset.card ≤ 23) ∧
      (g ∈ b.seven → Δ = 7 → H.edgeFinset.card ≤ 28) ∧
      (g ∈ b.eight → Δ = 8 → H.edgeFinset.card ≤ 35)) :
    (7 ≤ Δ → H.edgeFinset.card ≤ 7*Δ-21) ∧
    (Δ = 6 → H.edgeFinset.card ≤ 23) := by
  apply matching_four_bounds_of_charts G H e inj edges maximum sub strong free Δ cap charts cert
  intro j hj c amb pair cover lo _
  obtain ⟨r, same, arith, route⟩ := rows j (Nat.zero_le _) hj
  have id : charts[j]! = r.chart := by
    simp only [List.getElem!_eq_getElem?_getD, same, Option.getD_some]
  rw [id] at amb
  obtain ⟨f6,f7,f8⟩ := excepts r.chart c amb pair cover
  exact fourRowRouted_sound b r route G H c arith amb pair sub strong maximum free Δ lo cap f6 f7 f8

#print axioms fourRowsCovered_shard
#print axioms fourRowsCovered_join
#print axioms matching_four_of_verified_rows
end C8Skeleton.ContactMask

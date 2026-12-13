import MathProofs.C8StrongClique.Small
import MathProofs.C8StrongClique.Reduction
import MathProofs.C8StrongClique.Atlas3
import MathProofs.C8StrongClique.Atlas4
import MathProofs.C8StrongClique.Rows3
import MathProofs.C8StrongClique.Rows4
import MathProofs.C8StrongClique.Rows5
import MathProofs.C8StrongClique.Exceptions3
import MathProofs.C8StrongClique.Exceptions4
import MathProofs.C8StrongClique.Exceptions5

namespace C8Profile
open C8Skeleton C8MaxMatching

private theorem fromSix {d n : ℕ} (h : 6 ≤ d)
    (b : (7 ≤ d → n ≤ 7*d-21) ∧ (d = 6 → n ≤ 23)) : n ≤ target d := by
  rcases h.eq_or_lt with e | lt
  · subst d; exact b.2 rfl
  · rw [tail_eq lt]; exact b.1 lt

set_option maxHeartbeats 3000000 in
theorem Family.bound {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d k : ℕ}
    (F : Family G H d k) (lo : 3 ≤ d) : H.edgeFinset.card ≤ target d := by
  by_cases small : k ≤ 3
  · by_cases high : 7 ≤ d
    · rw [tail_eq high]
      exact small_maximum_edge_bound G H k d F.e F.sub F.cap F.inj F.edges F.maximum small high
    by_cases six : d = 6
    · subst d
      exact degree_six_of_maximum G H k F.e F.sub F.cap F.inj F.edges F.maximum small
    have le : d ≤ 5 := by omega
    by_cases three : k = 3
    · subst k
      exact F.three book3.rows book3_covers
        (checkedApply rows3_0_111 special3 lo le (book3.lookup_eq book3_valid) book3_size)
    have h := edge_count_of_maximum G H k d F.e F.sub F.cap F.inj F.edges F.maximum
    have hk : k ≤ 2 := by omega
    have arith : k*d + k.choose 2 + k ≤ target d := by
      interval_cases k <;> interval_cases d <;> decide
    exact h.trans arith
  have hk := F.seven
  have hs : 6 ≤ k → 6 ≤ d := F.capSix
  have casesK : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases casesK with rfl | rfl | rfl | rfl
  · by_cases le : d ≤ 10
    · exact F.four book4.rows book4_covers
        (checkedApply rows4_0_2637 special4 lo le (book4.lookup_eq book4_valid) book4_size)
    have h := edge_count_of_maximum G H 4 d F.e F.sub F.cap F.inj F.edges F.maximum
    rw [show (4 : ℕ).choose 2 = 6 by decide] at h
    rw [tail_eq (by omega)]
    omega
  · by_cases le : d ≤ 17
    · exact F.five (checkedApply (charts := supportBank5) rows5_0_471 special5 lo le
        (fun _ => rfl) rfl)
    have h := edge_count_of_maximum G H 5 d F.e F.sub F.cap F.inj F.edges F.maximum
    rw [show (5 : ℕ).choose 2 = 10 by decide] at h
    rw [tail_eq (by omega)]
    omega
  · exact fromSix (hs le_rfl) (matching_six_bounds G H F.e F.inj F.edges F.maximum F.sub
      F.strong F.free d F.cap)
  · have b := card_edges_le_of_matching_seven G H F.sub F.strong F.free F.e F.inj F.edges d
      (hs (by decide)) F.cap
    exact fromSix (hs (by decide)) ⟨fun _ => b,fun e => by subst d; omega⟩

theorem upper {V : Type} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}
    (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G) (cap : ∀ v, G.degree v ≤ d) :
    H.edgeFinset.card ≤ target d := by
  classical
  by_cases low : d ≤ 2
  · exact smallUpper G H low sub strong cap
  obtain ⟨k,e,inj,edges,maximum⟩ := exists_maximum_indexed H
  exact Family.bound (k := k) ⟨sub,strong,free,cap,e,inj,edges,maximum⟩ (by omega)

/-- The maximum size at every natural degree cap, with attainment. -/
theorem exact_profile (d : ℕ) : IsGreatest (sizes d) (target d) := by
  refine ⟨attained d,?_⟩
  rintro n ⟨V,inst,G,H,dG,dH,sub,strong,free,cap,rfl⟩
  exact upper G H sub strong free cap

theorem six_exceeds_formula : ∃ n ∈ sizes 6, 7 * 6 - 21 < n :=
  ⟨target 6,attained 6,by decide⟩

end C8Profile

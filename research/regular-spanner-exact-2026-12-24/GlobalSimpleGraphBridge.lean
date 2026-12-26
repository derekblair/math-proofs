import GlobalUnifiedExact
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
theorem seed_edgeSet_card {n:ℕ} (G:SimpleGraph (Fin n)) (A:Fin n→Fin n→Bool)
 (hA:∀ x y,A x y=true↔G.Adj x y) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false):
 (edgeSet A).card=G.edgeFinset.card:=by
  classical
  have hd (x:Fin n):GraphClassRows.d A x=G.degree x:=by
    rw [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]
    unfold GraphClassRows.d indicator
    simp_rw [hA]
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  have hh:=degreeSumEdges A hs hl
  simp_rw [hd] at hh
  rw [G.sum_degrees_eq_twice_card_edges] at hh
  omega
theorem goodSeed_iff_simpleGraph {k n e:ℕ} :
 GoodSeed k n e↔∃ G Q:SimpleGraph (Fin n),Q.IsRegularOfDegree k∧G≤Q∧
 (∀ x y,Q.Adj x y→G.Adj x y∨∃ z,G.Adj x z∧G.Adj z y)∧G.edgeFinset.card=e:=by
  classical
  constructor
  · rintro ⟨A,Q,hs,hl,hQs,hQl,hQd,hAQ,hCov,he⟩
    let g:SimpleGraph (Fin n):={Adj:=fun x y=>A x y=true,symm:=⟨by intro x y h; simpa [hs x y] using h⟩,loopless:=⟨by intro x h; rw [hl] at h; contradiction⟩}
    let q:SimpleGraph (Fin n):={Adj:=Q,symm:=⟨fun x y h=>(hQs x y).mp h⟩,loopless:=⟨hQl⟩}
    refine ⟨g,q,?_,?_,?_,?_⟩
    · intro x
      rw [←q.card_neighborFinset_eq_degree,q.neighborFinset_eq_filter]
      exact hQd x
    · exact fun x y h=>hAQ x y h
    · intro x y h
      rcases hCov x y h with he|ha|⟨z,_,h1,h2⟩
      · subst y
        exact False.elim (hQl x h)
      · exact Or.inl ha
      · exact Or.inr ⟨z,h1,h2⟩
    · rw [←seed_edgeSet_card g A (fun _ _=>Iff.rfl) hs hl]
      exact he
  · rintro ⟨g,q,hqr,hle,hcov,he⟩
    let A:Fin n→Fin n→Bool:=fun x y=>decide (g.Adj x y)
    have hA (x y:Fin n):A x y=true↔g.Adj x y:=by simp [A]
    have hs:∀ x y,A x y=A y x:=by intro x y; simp [A,g.adj_comm]
    have hl:∀ x,A x x=false:=by intro x; simp [A]
    refine ⟨A,q.Adj,hs,hl,fun x y=>q.adj_comm x y,fun x=>q.loopless.irrefl x,?_,?_,?_,?_⟩
    · intro x
      have hh:=hqr x
      rw [←q.card_neighborFinset_eq_degree,q.neighborFinset_eq_filter] at hh
      exact hh
    · intro x y h
      exact hle ((hA x y).mp h)
    · intro x y h
      rcases hcov x y h with h|⟨z,h1,h2⟩
      · exact Or.inr (Or.inl ((hA x y).mpr h))
      · exact Or.inr (Or.inr ⟨z,mem_univ _,(hA x z).mpr h1,(hA z y).mpr h2⟩)
    · rw [seed_edgeSet_card g A hA hs hl]
      exact he
theorem regular_spanner_exact_simpleGraph {k n:ℕ} (hk:1≤k) (hn:k+1≤n) (hpar:(n*k)%2=0):
 let m:=n-n/(k+1)+regularExcess k (n%(k+1))
 (∃ G Q:SimpleGraph (Fin n),Q.IsRegularOfDegree k∧G≤Q∧
 (∀ x y,Q.Adj x y→G.Adj x y∨∃ z,G.Adj x z∧G.Adj z y)∧G.edgeFinset.card=m)∧
 ∀ G Q:SimpleGraph (Fin n),Q.IsRegularOfDegree k→G≤Q→
 (∀ x y,Q.Adj x y→G.Adj x y∨∃ z,G.Adj x z∧G.Adj z y)→m≤G.edgeFinset.card := by
  classical
  dsimp only
  obtain ⟨h1,h2⟩:=regular_spanner_exact hk hn hpar
  exact ⟨goodSeed_iff_simpleGraph.mp h1,fun G Q hq hle hc=>h2 _ (goodSeed_iff_simpleGraph.mpr ⟨G,Q,hq,hle,hc,rfl⟩)⟩
#print axioms regular_spanner_exact_simpleGraph
end
end ShapeReduction

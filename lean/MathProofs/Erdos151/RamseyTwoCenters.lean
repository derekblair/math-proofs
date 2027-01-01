import MathProofs.Erdos151.RamseyTwoLinks

/-! Two vertices of live degree at most six suffice. The other two
vertices of the four-clique are left in the graph during the reduction. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Q : Finset V} {x y : V}

namespace TwoCenters

/-- The common outsider misses at least one of the two remaining
vertices. If it misses both we can keep xy. Otherwise its spoke at
x and the spoke to the missed vertex at y cover every shared clique. -/
theorem block (s : SmallCenter G Q x) (t : SmallCenter G Q y) (ne : x ≠ y) :
    ∃ R, BlockChoice G {x,y} R := by
  have xy := s.four.1 s.mem t.mem ne
  obtain ⟨w,m,yw,only,_,_⟩ := s.pair t.mem ne
  have xw := (mem_outsiders.mp m).1
  have n : w ∈ outsiders G Q y := outside_of_triangle yw xy.symm xw (mem_outsiders.mp m).2.2
  obtain ⟨b,k,bw⟩ := s.missing t.mem ne m yw
  have yb : y ≠ b := fun e => bw (e ▸ yw)
  obtain ⟨v,d,_,right⟩ := t.separate s.mem ne.symm k yb n xw bw
  by_cases more : ∃ a ∈ Q, ¬ G.Adj a w ∧ a ≠ b
  · obtain ⟨a,j,aw,ab⟩ := more
    have xa : x ≠ a := fun e => aw (e ▸ xw)
    obtain ⟨u,l,yu,left⟩ := s.separate t.mem ne j xa m yw aw
    have av : a ≠ v := fun e => (mem_outsiders.mp d).2.2 (e ▸ j)
    have ub : u ≠ b := fun e => (mem_outsiders.mp l).2.2 (e.symm ▸ k)
    have uv : u ≠ v := fun e => yu (e.symm ▸ (mem_outsiders.mp d).1)
    have dis : Disjoint ({a,u} : Finset V) {b,v} := by
      apply disjoint_left.mpr
      intro r i h
      rw [mem_insert,mem_singleton] at i h
      rcases i with ra|ru <;> rcases h with rb|rv
      · exact ab (ra.symm.trans rb)
      · exact av (ra.symm.trans rv)
      · exact ub (ru.symm.trans rb)
      exact uv (ru.symm.trans rv)
    exact ⟨_,left.block right xy (Or.inl dis)⟩
  have all (a) (j : a ∈ Q) (aw : ¬ G.Adj a w) : a = b :=
    Classical.byContradiction fun diff => more ⟨a,j,aw,diff⟩
  have xb : x ≠ b := fun e => bw (e ▸ xw)
  obtain ⟨I,wi,left⟩ := s.shared t.mem k xb m yw bw all
  refine ⟨_,left.block right xy (Or.inr ?_)⟩
  intro C clique maximal xc yc
  by_cases bc : b ∈ C
  · exact ⟨b,bc,Or.inr (mem_insert_self _ _)⟩
  obtain ⟨r,i,no⟩ : ∃ r ∈ C, ¬ G.Adj b r := by
    by_contra! adj
    exact bc (maximal b adj)
  have out : r ∉ Q := fun j => no (s.four.1 k j (fun e => bc (e.symm ▸ i)))
  have xr := clique xc i (fun e => out (e ▸ s.mem))
  have yr := clique yc i (fun e => out (e ▸ t.mem))
  have rwEq := only r (outside_of_triangle xr xy yr out) yr
  exact ⟨w,rwEq ▸ i,Or.inl wi⟩

end TwoCenters

/-- This condition allows the earlier pair tests to be mixed with
the choice of two small centers on a clique-by-clique basis. -/
def TwoCenterCondition (G : SimpleGraph V) : Prop :=
  ∀ Q : Finset V, G.IsNClique 4 Q → ¬ Determined G Q →
    (∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ MissedIndependent G x y) ∨
    ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ (liveLink G univ x).card ≤ 6 ∧ (liveLink G univ y).card ≤ 6

theorem TwoCenterCondition.reduce (p : TwoCenterCondition G) : HasReduction G := by
  apply HasReduction.of_blocks
  intro U bad smaller
  unfold FourCliqueCondition at bad
  push Not at bad
  obtain ⟨Q,q,fail⟩ := bad
  obtain ⟨host,sub⟩ := inside_four q
  by_cases pair : ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ MissedIndependent (inside G U) x y
  · obtain ⟨x,i,y,j,ne,test⟩ := pair
    obtain ⟨I,choice⟩ := LinkChoice.of_pair (q.1 i j ne) test
    exact HasReduction.restore_block choice.block (smaller {x} x (sub i) (mem_singleton_self _))
  have center {a} (i : a ∈ Q) (low : (liveLink G univ a).card ≤ 6) :
      SmallCenter (inside G U) Q a :=
    ⟨q,fail,i,(card_le_card (live_inside G U a)).trans low,
      fun b j ne test => pair ⟨a,i,b,j,ne,test⟩⟩
  rcases p Q host (fun d => fail (d.restrict sub)) with ⟨x,i,y,j,ne,test⟩|⟨x,i,y,j,ne,a,b⟩
  · exact (pair ⟨x,i,y,j,ne,test.restrict (sub j)⟩).elim
  obtain ⟨R,ok⟩ := TwoCenters.block (center i a) (center j b) ne
  exact HasReduction.restore_block ok (smaller {x,y} x (sub i) (mem_insert_self _ _))

theorem bound_of_two_centers (G : SimpleGraph V) (p : TwoCenterCondition G) (h : Forces V 13) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  p.reduce.transfer fun H _ hk => free_of_forces13 H hk h

theorem bound_of_two_live_six (G : SimpleGraph V)
    (low : ∀ Q : Finset V, G.IsNClique 4 Q → ¬ Determined G Q →
      ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ (liveLink G univ x).card ≤ 6 ∧ (liveLink G univ y).card ≤ 6)
    (h : Forces V 13) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_of_two_centers G (fun Q q bad => Or.inr (low Q q bad)) h

end Erdos151

import MathProofs.C10StrongClique.Small.Count

namespace C10Profile
open Finset SimpleGraph

def Cover {V : Type} (H : SimpleGraph V) (n : ℕ) := ∃ R : Finset V, R.card = n ∧
  ∀ ⦃x y⦄, H.Adj x y → x ∈ R ∨ y ∈ R

namespace Barrier

/-- Budgets are superadditive in the half-order for the indicated ranges. -/
def budget (d j : ℕ) : ℕ :=
  if d = 4 then 4*j + (if j = 3 then 2 else j/2)
  else if d = 5 then 5*j + (if 3 ≤ j then 2 else 0)
  else if d ≤ 8 then (d+1)*j
  else if d = 9 then 9*j
  else if d = 10 then 10*j
  else 11*j - 3

def limit (d : ℕ) := if d ≤ 8 then 4 else if d ≤ 10 then 5 else 6

theorem superadd {d i j : ℕ} (_lo : 4 ≤ d) (l : i+j ≤ limit d) :
    budget d i + budget d j ≤ budget d (i+j) := by
  unfold budget
  split_ifs <;> first | omega | (unfold limit at l; split_ifs at l <;> omega) |
    (rw [Nat.mul_add])

theorem add_up {I : Type} {d : ℕ} (f : I → ℕ) (lo : 4 ≤ d) (s : Finset I)
    (le : ∑ i ∈ s, f i ≤ limit d) :
    ∑ i ∈ s, budget d (f i) ≤ budget d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi] at le
    rw [sum_insert hi,sum_insert hi]
    exact (Nat.add_le_add_left (ih (by omega)) _).trans (superadd lo le)

variable {V : Type} [Fintype V] {H G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d k : ℕ}

set_option maxHeartbeats 2000000 in
private theorem scalar (n d e : ℕ) (_lo : 4 ≤ d) (l : n/2 ≤ limit d)
    (cl : e ≤ n.choose 2) (deg : 2*e ≤ n*d)
    (five : d = 4 → n = 5 → e ≤ 9) (ten : n = 10 → e ≤ 37)
    (eleven : n = 11 → e ≤ 42) (twelve : n = 12 → e ≤ 50)
    (thirteen : n = 13 → e ≤ 57) : e ≤ budget d (n/2) := by
  have top : n ≤ 13 := by unfold limit at l; split_ifs at l <;> omega
  unfold limit at l
  interval_cases n <;> norm_num [budget,Nat.choose] at * <;>
    first | omega | (split_ifs at * <;> omega)

theorem enough [DecidableEq V] (sub : H ≤ G) (strong : StrongEdges G H)
    (free : Free G) (lo : 4 ≤ d) (cap : ∀ v, G.degree v ≤ d)
    (big : 10 < H.edgeFinset.card) (S : Finset V) (l : S.card/2 ≤ limit d) :
    (H.induce (S : Set V)).edgeFinset.card ≤ budget d (S.card/2) := by
  let K := H.induce (S : Set V)
  have h := free.pull K (Function.Embedding.subtype _) (fun _ _ h => sub h)
  have n : Fintype.card (↥(S : Set V)) = S.card := by simp
  have deg : 2*K.edgeFinset.card ≤ S.card*d := by
    rw [← sum_degrees_eq_twice_card_edges]
    have m (i : ↥S) : K.degree i ≤ d := by
      have z := induced_cap (H := H) (fun x => (H.degree_le_of_le sub).trans (cap x)) (S : Set V) i
      simp only [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset,
        Set.toFinset_card,Fintype.card_eq_nat_card] at z ⊢
      exact z
    exact (sum_le_sum (fun i _ => m i)).trans (by simp)
  apply scalar _ _ _ lo l (by simpa using K.card_edgeFinset_le_card_choose_two) deg
  · intro a e
    subst d; exact five sub strong cap big S e
  · exact fun a => Density.ten h (n.trans a)
  · exact fun a => Density.eleven h (n.trans a)
  · exact fun a => Density.twelve h (n.trans a)
  · exact fun a => Density.thirteen h (n.trans a)

theorem bound (sub : H ≤ G) (strong : StrongEdges G H)
    (free : Free G) (lo : 4 ≤ d) (cap : ∀ v, G.degree v ≤ d)
    (big : 10 < H.edgeFinset.card) (m : SmallMatching H k) (sm : k ≤ limit d) :
    ∃ r j, r+j ≤ k ∧ H.edgeFinset.card ≤ r*d + budget d j ∧ (j = 0 → Cover H r) := by
  classical
  obtain ⟨R,I,_,F,total,_,pieces⟩ := decomposition H m
  let f (i : I) := (F i).card / 2
  have l : ∑ i, f i ≤ limit d := by unfold f; omega
  have single (i : I) : f i ≤ ∑ j, f j := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine ⟨R.card,∑ i, f i,total,?_,?_⟩
  · apply (sum_bound R F (fun x => (H.degree_le_of_le sub).trans (cap x)) pieces).trans
    exact Nat.add_le_add_left ((sum_le_sum (fun i _ => enough sub strong free lo cap big
      (F i) ((single i).trans l))).trans (add_up f lo _ l)) _
  intro eq
  refine ⟨R,rfl,?_⟩
  intro x y h
  rcases pieces h with a|b|⟨i,a,b⟩
  · exact .inl a
  · exact .inr b
  · have z := (single i).trans_eq eq
    unfold f at z
    exact (h.ne (card_le_one.mp (show (F i).card ≤ 1 by omega) x a y b)).elim

end Barrier
end C10Profile

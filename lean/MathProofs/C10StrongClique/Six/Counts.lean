import MathProofs.C10StrongClique.Small.Budget

/-! Degree accounting on arbitrary subsets. We keep the vertices in the
original type when summing across a cut. -/

namespace C10Profile.Six
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def edges (S : Finset V) := (G.induce (S : Set V)).edgeFinset.card
def num (S : Finset V) (x : V) := (G.neighborFinset x ∩ S).card

theorem degree_on (S : Finset V) (x : S) :
    (G.induce (S : Set V)).degree x = num G S x := by
  rw [← card_neighborFinset_eq_degree,← card_map (f := Function.Embedding.subtype _)]
  unfold num
  congr 1
  ext v
  simp only [mem_map,mem_neighborFinset,mem_inter,Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨h,y.property⟩
  · rintro ⟨h,hv⟩
    exact ⟨⟨v,hv⟩,h,rfl⟩

theorem twice (S : Finset V) : ∑ x ∈ S, num G S x = 2 * edges G S := by
  unfold edges
  rw [← sum_degrees_eq_twice_card_edges,← Finset.sum_attach]
  exact sum_congr rfl fun i _ => (degree_on G S i).symm

theorem cross (S T : Finset V) : ∑ x ∈ S, num G T x = ∑ y ∈ T, num G S y := by
  have count (U : Finset V) (x : V) : num G U x = ∑ y ∈ U, if G.Adj x y then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    unfold num
    congr 1
    ext y
    simp [and_comm]
  simp only [count]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    by_cases h : G.Adj x y
    · simp [h,h.symm]
    · simp [h,show ¬ G.Adj y x from fun t => h t.symm]

theorem split (S : Finset V) (x : V) :
    num G S x + num G Sᶜ x = G.degree x := by
  unfold num
  rw [← card_neighborFinset_eq_degree,← card_union_of_disjoint (by
    simp [Finset.disjoint_left]; grind),← inter_union_distrib_left,union_compl,inter_univ]

theorem cut (S : Finset V) :
    2 * edges G S + ∑ x ∈ Sᶜ, num G S x = ∑ x ∈ S, G.degree x := by
  rw [← twice,cross G Sᶜ S,← sum_add_distrib]
  exact sum_congr rfl fun x _ => split G S x

theorem total (S : Finset V) :
    edges G S + (∑ x ∈ Sᶜ, num G S x) + edges G Sᶜ = G.edgeFinset.card := by
  have t := sum_add_sum_compl S (fun x => G.degree x)
  rw [sum_degrees_eq_twice_card_edges,← cut,← cut G Sᶜ,compl_compl,cross G S Sᶜ] at t
  omega

theorem add (S : Finset V) (x : V) (hx : x ∉ S) :
    edges G (insert x S) = edges G S + num G S x := by
  have eq (v : V) : num G (insert x S) v = num G S v + if G.Adj v x then 1 else 0 := by
    unfold num
    by_cases e : G.Adj v x
    · rw [ite_eq_left e,inter_insert_of_mem ((G.mem_neighborFinset _ _).mpr e),
        card_insert_of_notMem (by simp [hx])]
    · rw [ite_eq_right e,inter_insert_of_notMem (by simpa using e),Nat.add_zero]
  have h := twice G (insert x S)
  rw [sum_insert hx,eq,ite_eq_right (G.loopless.irrefl x),Nat.add_zero] at h
  simp_rw [eq] at h
  rw [sum_add_distrib,twice,← sum_filter,sum_const,smul_eq_mul,mul_one] at h
  have e : S.filter (fun v => G.Adj v x) = G.neighborFinset x ∩ S := by
    ext y
    simp [and_comm,adj_comm]
  rw [e] at h
  unfold num at *
  omega

theorem mono_num {S : Finset V} {x : V} : num G S x ≤ G.degree x :=
  (card_le_card inter_subset_left).trans (G.card_neighborFinset_eq_degree _).le

theorem cut_limit {Δ : ℕ} (cap : ∀ x, G.degree x ≤ Δ) (S : Finset V) :
    2 * edges G S + ∑ x ∈ Sᶜ, num G S x ≤ S.card*Δ := by
  rw [cut]
  exact (sum_le_sum (s := S) (fun v _ => cap v)).trans (by simp)

theorem whole : edges G univ = G.edgeFinset.card := by
  have h := cut G univ
  rw [sum_degrees_eq_twice_card_edges,compl_univ,sum_empty] at h
  omega

omit [Fintype V] [DecidableEq V] in
theorem choose_bound (S : Finset V) : edges G S ≤ S.card.choose 2 := by
  simpa [edges] using (G.induce (S : Set V)).card_edgeFinset_le_card_choose_two

end C10Profile.Six

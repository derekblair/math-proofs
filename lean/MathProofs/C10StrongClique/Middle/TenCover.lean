import MathProofs.C10StrongClique.Middle.Pentagon
import MathProofs.C10StrongClique.Cover

/-! For a cover of size six, discard a vertex of large total deficit,
if there is one. The remaining nonedge pentagon needs only four
common neighbors per pair and five for a single pair. -/

namespace C10Profile.Middle
open Finset SimpleGraph

variable {V : Type} [Fintype V] {K : SimpleGraph V} [DecidableRel K.Adj]

private theorem pair_cost {x y : V} (ne : x ≠ y) :
    K.degree x + K.degree y ≤ K.edgeFinset.card + 1 := by
  classical
  have le : (K.incidenceFinset x ∪ K.incidenceFinset y).card ≤ K.edgeFinset.card :=
    card_le_card (union_subset (K.incidenceFinset_subset _) (K.incidenceFinset_subset _))
  have one : K.incidenceFinset x ∩ K.incidenceFinset y ⊆ {s(x,y)} := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro h
      obtain ⟨l,r⟩ := mem_inter.mp h
      have p : x ∈ s(a,b) := (mem_incidenceFinset.mp l).2
      have q : y ∈ s(a,b) := (mem_incidenceFinset.mp r).2
      simp only [Sym2.mem_iff] at p q
      rcases p with rfl|rfl <;> rcases q with rfl|rfl <;>
        first | exact (ne rfl).elim | exact mem_singleton_self _ |
          exact mem_singleton.mpr (Sym2.eq_swap)
  have t := card_le_card one
  rw [card_singleton] at t
  have h := card_union_add_card_inter (K.incidenceFinset x) (K.incidenceFinset y)
  rw [card_incidenceFinset_eq_degree,card_incidenceFinset_eq_degree] at h
  omega

private theorem ordered (K : SimpleGraph V) [DecidableRel K.Adj] (n : Fintype.card V = 6)
    (D : V → ℕ) (budget : K.edgeFinset.card + ∑ v, D v ≤ 5) :
    ∃ p : Fin 5 ↪ V, (∀ i, ¬ K.Adj (p i) (p (i+1))) ∧
      (∀ i, K.degree (p i) + D (p i) ≤ 3) ∧
      ∃ i, K.degree (p i) + D (p i) ≤ 2 ∧ K.degree (p (i+1)) + D (p (i+1)) ≤ 2 := by
  classical
  let t (v : V) := K.degree v + D v
  by_cases low : ∀ v, t v ≤ 2
  · obtain ⟨p,h⟩ := sparse K n (fun v => (Nat.le_add_right _ _).trans (low v)) (by omega)
    exact ⟨p,h,fun i => (low _).trans (by decide),0,low _,low _⟩
  push Not at low
  obtain ⟨x,hx⟩ := low
  have one : D x ≤ ∑ v, D v := single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have dx : 3 ≤ K.degree x + D x := hx
  obtain ⟨p,away,no⟩ := drop K n (x := x) (by omega)
  have bound (i : Fin 5) : t (p i) ≤ 3 := by
    have c := pair_cost (K := K) (away i)
    have m : D (p i) + D x ≤ ∑ v, D v := by
      have h := sum_le_sum_of_subset (f := D) (subset_univ ({p i,x} : Finset V))
      simpa [away i] using h
    unfold t
    omega
  refine ⟨p,no,bound,?_⟩
  have total : ∑ i, t (p i) ≤ 7 := by
    have sub : insert x (univ.map p) ⊆ univ := subset_univ _
    have h := sum_le_sum_of_subset (f := t) sub
    have miss : x ∉ univ.map p := by
      intro h
      obtain ⟨i,_,e⟩ := mem_map.mp h
      exact away i e
    rw [sum_insert miss,sum_map] at h
    unfold t at h
    rw [sum_add_distrib (s := univ) (f := fun v : V => K.degree v),
      sum_degrees_eq_twice_card_edges] at h
    unfold t
    omega
  by_contra! bad
  have large (i : Fin 5) : 3 ≤ t (p i) + t (p (i+1)) := by
    specialize bad i
    unfold t; omega
  have h := sum_le_sum (s := univ) (fun i _ => large i)
  have shift : ∑ i : Fin 5, t (p (i+1)) = ∑ i, t (p i) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun i => t (p i))
  rw [sum_add_distrib,shift,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h
  omega

omit [Fintype V] in
private theorem choose_five (S : Fin 5 → Finset V) (big : ∀ i, 4 ≤ (S i).card)
    (j : Fin 5) (last : 5 ≤ (S j).card) : ∃ q : Fin 5 ↪ V, ∀ i, q i ∈ S i := by
  classical
  let e : Fin 5 ≃ Fin 5 := Equiv.swap 0 j
  obtain ⟨p,hp⟩ := Common.transversal (fun i : Fin 4 => S (e i.succ)) (fun _ => big _)
  have sm : (univ.map p).card < (S j).card := by rw [card_map,card_univ,Fintype.card_fin]; exact last
  obtain ⟨x,hx,ne⟩ := not_subset.mp (not_le_of_gt sm ∘ card_le_card)
  let f : Fin 5 ↪ V := ⟨Fin.cons x p,Fin.cons_injective_of_injective
    (fun ⟨i,eq⟩ => ne (mem_map.mpr ⟨i,mem_univ _,eq⟩)) p.injective⟩
  have h (i) : f i ∈ S (e i) := by
    cases i using Fin.cases with
    | zero => simpa [e,f] using hx
    | succ i => exact hp i
  refine ⟨e.symm.toEmbedding.trans f,fun i => ?_⟩
  simpa using h (e.symm i)

theorem cover_ten {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ x, G.degree x ≤ 10) (cover : Cover H 6) : H.edgeFinset.card ≤ 54 := by
  classical
  by_contra! large
  obtain ⟨R,size,c⟩ := cover
  let J := G.induce (R : Set V)
  obtain ⟨D,h,eq⟩ := Common.allocation (a := 5) R c sub cap (by omega)
  obtain ⟨v,gap,b,⟨j,l,r⟩⟩ := ordered J (by simpa using size) D h
  let p : Fin 5 ↪ V := v.trans (Function.Embedding.subtype _)
  have mem (i) : p i ∈ R := (v i).property
  let S (i : Fin 5) := Common.ext G R (p i) ∩ Common.ext G R (p (i+1))
  have many (i : Fin 5) (k : ℕ) (small : k ≤ 3) (u : J.degree (v i) + D (v i) ≤ k)
      (w : J.degree (v (i+1)) + D (v (i+1)) ≤ k) : 7-k ≤ (S i).card := by
    apply Common.many (r := 7-k) sub strong free
      (fun e => (show ∀ i : Fin 5, i ≠ i+1 by decide) i (p.injective e)) (gap i)
    · have a : (Common.ext H R (p i)).card + J.degree (v i) + D (v i) = 10 := eq _
      omega
    · have a : (Common.ext H R (p (i+1))).card + J.degree (v (i+1)) + D (v (i+1)) = 10 := eq _
      omega
  obtain ⟨q,hq⟩ := choose_five S (fun i => many i 3 le_rfl (b _) (b _)) j (many j 2 (by decide) l r)
  apply Common.alternating free p q
  · exact fun i j e => (mem_sdiff.mp (mem_inter.mp (hq j)).1).2 (e ▸ mem i)
  intro i
  obtain ⟨a,b⟩ := mem_inter.mp (hq i)
  exact ⟨(G.mem_neighborFinset _ _).mp (mem_sdiff.mp a).1,
    (G.mem_neighborFinset _ _).mp (mem_sdiff.mp b).1⟩

end C10Profile.Middle

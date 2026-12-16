import MathProofs.C10StrongClique.Common

/-! In the complement of a graph with at most two edges, any five
vertices support a five-cycle. Lift such a cycle through distinct
outside common neighbors. -/

namespace C10Profile.Common
open Finset SimpleGraph

def order (i : Fin 12) : Fin 5 → Fin 5 :=
  (![![0, 1, 2, 3, 4],
     ![0, 1, 2, 4, 3],
     ![0, 1, 3, 2, 4],
     ![0, 1, 3, 4, 2],
     ![0, 1, 4, 2, 3],
     ![0, 1, 4, 3, 2],
     ![0, 2, 1, 3, 4],
     ![0, 2, 1, 4, 3],
     ![0, 2, 3, 1, 4],
     ![0, 2, 4, 1, 3],
     ![0, 3, 1, 2, 4],
     ![0, 3, 2, 1, 4]] : Fin 12 → Fin 5 → Fin 5) i

private theorem order_inj : ∀ i a b, order i a = order i b → a = b := by decide +kernel

set_option maxHeartbeats 0 in
private theorem orders : ∀ x y : Sym2 (Fin 5), ∃ i : Fin 12, ∀ j : Fin 5,
    s(order i j, order i (j+1)) ≠ x ∧ s(order i j, order i (j+1)) ≠ y := by decide +kernel

theorem avoid (K : SimpleGraph (Fin 5)) [DecidableRel K.Adj] (sz : K.edgeFinset.card ≤ 2) :
    ∃ p : Fin 5 ↪ Fin 5, ∀ i, ¬ K.Adj (p i) (p (i+1)) := by
  have cover : ∃ x y, ∀ e ∈ K.edgeFinset, e = x ∨ e = y := by
    by_cases h : K.edgeFinset.Nonempty
    · obtain ⟨x,hx⟩ := h
      have b : (K.edgeFinset.erase x).card ≤ 1 := by rw [card_erase_of_mem hx]; omega
      by_cases w : (K.edgeFinset.erase x).Nonempty
      · obtain ⟨y,hy⟩ := w
        exact ⟨x,y,fun e he => or_iff_not_imp_left.mpr fun n =>
          card_le_one.mp b e (mem_erase.mpr ⟨n,he⟩) y hy⟩
      exact ⟨x,x,fun e he => or_iff_not_imp_left.mpr fun n =>
        (w ⟨e,mem_erase.mpr ⟨n,he⟩⟩).elim⟩
    exact ⟨s(0,0),s(0,0),fun e he => (h ⟨e,he⟩).elim⟩
  obtain ⟨x,y,h⟩ := cover
  obtain ⟨i,hi⟩ := orders x y
  refine ⟨⟨order i,fun _ _ => order_inj i _ _⟩,?_⟩
  intro j e
  exact (h _ (mem_edgeFinset.mpr (K.mem_edgeSet.mpr e))).elim (hi j).1 (hi j).2

variable {V : Type}

theorem pentagon [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (sz : K.edgeFinset.card ≤ 2) (n : 5 ≤ Fintype.card V) :
    ∃ p : Fin 5 ↪ V, ∀ i, ¬ K.Adj (p i) (p (i+1)) := by
  classical
  obtain ⟨f⟩ : Nonempty (Fin 5 ↪ V) := Function.Embedding.nonempty_of_card_le (by simpa using n)
  let J := K.comap f
  have inc : J.edgeFinset.image (Sym2.map f) ⊆ K.edgeFinset := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    induction a using Sym2.inductionOn with
    | _ x y => exact mem_edgeFinset.mpr (K.mem_edgeSet.mpr (J.mem_edgeSet.mp (mem_edgeFinset.mp ha)))
  have l := (card_le_card inc).trans sz
  rw [card_image_of_injective _ (Sym2.map.injective f.injective)] at l
  obtain ⟨p,h⟩ := avoid J l
  exact ⟨p.trans f,h⟩

theorem transversal {n : ℕ} (S : Fin n → Finset V) (h : ∀ i, n ≤ (S i).card) :
    ∃ p : Fin n ↪ V, ∀ i, p i ∈ S i := by
  classical
  induction n with
  | zero => exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih (fun i => S i.succ) (fun i => (Nat.le_succ _).trans (h _))
    have small : (univ.map p).card < (S 0).card := by rw [card_map,card_univ,Fintype.card_fin]; exact h _
    obtain ⟨x,hx,ne⟩ := not_subset.mp (not_le_of_gt small ∘ card_le_card)
    have inj : Function.Injective (Fin.cons x p : Fin (n+1) → V) :=
      Fin.cons_injective_of_injective (fun ⟨i,eq⟩ => ne (mem_map.mpr ⟨i,mem_univ _,eq⟩)) p.injective
    refine ⟨⟨Fin.cons x p,inj⟩,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact hp i

theorem alternating {G : SimpleGraph V} (free : Free G) (p q : Fin 5 ↪ V)
    (dis : ∀ i j, p i ≠ q j) (e : ∀ i, G.Adj (p i) (q i) ∧ G.Adj (p (i+1)) (q i)) :
    False := by
  let f (x : Fin 5 × Bool) := if x.2 then q x.1 else p x.1
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    cases a <;> cases b <;> simp [f,dis,fun i j => (dis i j).symm]
  let g (i : Fin 10) : Fin 5 × Bool := (⟨(i.val/2)%5,by omega⟩,i.val%2 == 1)
  have ig : ∀ i j, g i = g j → i = j := by unfold g; decide
  apply Fan.ring free (f ∘ g) (inj.comp (fun i j => ig i j))
  intro i
  fin_cases i
  · exact (e 0).1
  · exact (e 0).2.symm
  · exact (e 1).1
  · exact (e 1).2.symm
  · exact (e 2).1
  · exact (e 2).2.symm
  · exact (e 3).1
  · exact (e 3).2.symm
  · exact (e 4).1
  · exact (e 4).2.symm

end C10Profile.Common

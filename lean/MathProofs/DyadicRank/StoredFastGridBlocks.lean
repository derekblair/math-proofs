import MathProofs.DyadicRank.StoredFastGridTile

/-! Share every square product across all its output lanes. Only
the additions along the contracted block axis are charged per lane.
The empty contracted axis reuses the same zero as the padding. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset
open StoredCut (Pool Scalar RingAt Can stock)
open scoped Classical
variable {I K J : Type} [CommRing K] {U : Pool I} {q b d a m c : ℕ}

theorem gridSum (hz : Can U 0 (0 : Scalar I K)) (s : Finset J) (f : J → Scalar I K)
    (h : ∀ j ∈ s, Can U 0 (f j)) : Can U s.card (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simpa only [card_empty,sum_empty] using hz
  | @insert j s hj ih =>
    rw [sum_insert hj,card_insert_of_notMem hj]
    exact ((h j (mem_insert_self _ _)).add
      (ih (fun i hi => h i (mem_insert_of_mem hi)))).raise (by omega)

set_option maxHeartbeats 1200000 in
theorem gridBlocks [Fact q.Prime] (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (U : Pool I)
    (hz : Can U 0 (0 : RingAt I q))
    (A : (Fin a × Fin d) → (Fin m × Fin d) → RingAt I q)
    (B : (Fin m × Fin d) → (Fin c × Fin d) → RingAt I q)
    (ha : ∀ i j, Can U 0 (A i j)) (hb : ∀ i j, Can U 0 (B i j)) :
    ∃ W : Pool I, W.card ≤ a*m*c*(tileCost b d+d^2) ∧
      ∀ i j, Can (U ∪ W) 0 (∑ k, A i k * B k j) := by
  let P := fun (v : Fin a × Fin m × Fin c) (S : Pool I) =>
    ∀ i j : Fin d, Can S 0 (∑ r : Fin d, A (v.1,i) (v.2.1,r) * B (v.2.1,r) (v.2.2,j))
  have buy (v : Fin a × Fin m × Fin c) :
      ∃ W : Pool I, W.card ≤ tileCost b d ∧ P v (U ∪ W) :=
    gridTile hq ho U hz (fun i r => A (v.1,i) (v.2.1,r))
      (fun r j => B (v.2.1,r) (v.2.2,j))
      (fun i r => ha (v.1,i) (v.2.1,r)) (fun r j => hb (v.2.1,r) (v.2.2,j))
  obtain ⟨X,hx,hp⟩ := StoredCut.pool U univ P (fun _ => tileCost b d)
    (fun _ _ _ hsub he i j => (he i j).mono hsub le_rfl) (fun v _ => buy v)
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.nsmul_eq_mul] at hx
  let F := fun e : (Fin a × Fin d) × (Fin c × Fin d) => ∑ k, A e.1 k * B k e.2
  have add (e : (Fin a × Fin d) × (Fin c × Fin d)) : Can (U ∪ X) m (F e) := by
    obtain ⟨⟨x,i⟩,⟨y,j⟩⟩ := e
    dsimp only [F]
    rw [Fintype.sum_prod_type]
    have hz' : Can (U ∪ X) 0 (0 : RingAt I q) := hz.mono subset_union_left le_rfl
    have ht := gridSum hz' univ
      (fun t : Fin m => ∑ r : Fin d, A (x,i) (t,r) * B (t,r) (y,j))
      (fun t _ => hp (x,t,y) (mem_univ _) i j)
    rw [card_univ,Fintype.card_fin] at ht
    exact ht
  obtain ⟨Y,hy,he⟩ := stock univ F (fun e _ => add e)
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at hy
  refine ⟨X ∪ Y,(card_union_le _ _).trans ((Nat.add_le_add hx hy).trans_eq (by ring)),?_⟩
  intro i j
  rw [← union_assoc]
  exact he (i,j) (mem_univ _)

end DyadicRank.StoredFast

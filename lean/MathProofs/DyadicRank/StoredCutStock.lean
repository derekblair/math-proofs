import MathProofs.DyadicRank.StoredCutStrip

/-! Pay for the coordinates of each vertex before choosing a tuple
of strip indices. Each tuple then needs only products, one weight
per vertex and a running sum on the shore. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset Hier
open scoped Classical
variable {I K V : Type} [CommRing K] {m p R h : ℕ}

theorem rowStock (d : Fin m → ℕ) (f : (i : Fin m) → Fin (d i) → Scalar I K)
    (hd : ∀ i, d i ≤ R) (hf : ∀ i j, Can ∅ h (f i j)) :
    ∃ W : Pool I, W.card ≤ m*(R*h) ∧ ∀ i j, Can (∅ ∪ W) 0 (f i j) := by
  have buy (i : Fin m) : ∃ W : Pool I, W.card ≤ R*h ∧ ∀ j, Can (∅ ∪ W) 0 (f i j) := by
    obtain ⟨W,hw,he⟩ := stock univ (f i) (fun j _ => hf i j)
    rw [card_univ,Fintype.card_fin] at hw
    exact ⟨W,hw.trans (Nat.mul_le_mul_right h (hd i)),fun j => he j (mem_univ _)⟩
  obtain ⟨W,hw,he⟩ := pool (I := I) ∅ univ (fun i U => ∀ j, Can U 0 (f i j))
    (fun _ => R*h) (fun _ _ _ hu hx j => (hx j).mono hu le_rfl) (fun i _ => buy i)
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hw
  exact ⟨W,hw,fun i => he i (mem_univ _)⟩

theorem shoreStock {s : Finset V} {c : V → ℕ} (d : Fin m → ℕ)
    (f : (i : Fin m) → Fin (d i) → V → Scalar I K)
    (u : V → Scalar I K) (hu : ∀ x, Can ∅ 0 (u x))
    (hm : m ≤ p) (hd : ∀ i, d i ≤ R)
    (hf : ∀ i j, ∀ x ∈ s, Can ∅ (c x) (f i j x)) :
    ∃ W : Pool I, W.card ≤ (∑ x ∈ s, c x)*(p*R) ∧
      ∀ j : (i : Fin m) → Fin (d i), Can (∅ ∪ W) (1+s.card*(p+3))
        (∑ x ∈ s, u x * ∏ i, f i (j i) x) := by
  obtain ⟨W,hw,he⟩ := pool (I := I) ∅ s (fun x U => ∀ i j, Can U 0 (f i j x))
    (fun x => m*(R*c x)) (fun _ _ _ hsub hx i j => (hx i j).mono hsub le_rfl)
    (fun x hx => rowStock d (fun i j => f i j x) hd (fun i j => hf i j x hx))
  refine ⟨W,hw.trans ?_,?_⟩
  · rw [← mul_sum,← mul_sum]
    exact (Nat.mul_le_mul_right _ hm).trans_eq (by ring)
  · intro j
    refine total (a := p+2) s (fun x => u x * ∏ i, f i (j i) x) ?_
    intro x hx
    have ha := times univ (fun i => f i (j i) x) (fun i _ => he x hx i (j i))
    rw [card_univ,Fintype.card_fin] at ha
    have hb : Can (∅ ∪ W) 0 (u x) := (hu x).mono (empty_subset _) le_rfl
    exact (hb.mul ha).raise (by omega)

theorem bothStock {s t : Finset V} {c : V → ℕ} (a : Rect V (Scalar I K))
    (u v : V → Scalar I K) (hu : ∀ x, Can ∅ 0 (u x)) (hv : ∀ y, Can ∅ 0 (v y))
    (hl : a.length ≤ p) (hw : ∀ w ∈ a, w.length ≤ R ∧ Priced s t c w) :
    ∃ W : Pool I, W.card ≤ ((∑ x ∈ s, c x)+(∑ y ∈ t, c y))*(p*R) ∧
      ∀ j : Index a, Can (∅ ∪ W) ((1+s.card*(p+3))+(1+t.card*(p+3))+1)
        ((∑ x ∈ s, u x * first a x j) * ∑ y ∈ t, v y * second a y j) := by
  let d := fun i : Fin a.length => (a.get i).length
  have hd (i : Fin a.length) : d i ≤ R := (hw _ (List.get_mem a i)).1
  obtain ⟨X,hx,hf⟩ := shoreStock (s := s) (c := c) d
    (fun i k => ((a.get i).get k).1) u hu hl hd
    (fun i k => ((hw _ (List.get_mem a i)).2 _ (List.get_mem (a.get i) k)).1)
  obtain ⟨Y,hy,hg⟩ := shoreStock (s := t) (c := c) d
    (fun i k => ((a.get i).get k).2) v hv hl hd
    (fun i k => ((hw _ (List.get_mem a i)).2 _ (List.get_mem (a.get i) k)).2)
  refine ⟨X ∪ Y,(card_union_le _ _).trans ((Nat.add_le_add hx hy).trans_eq ?_),?_⟩
  · rw [add_mul]
  · intro j
    have hi : ∅ ∪ X ⊆ ∅ ∪ (X ∪ Y) := union_subset_union (Subset.refl _) subset_union_left
    have hj : ∅ ∪ Y ⊆ ∅ ∪ (X ∪ Y) := union_subset_union (Subset.refl _) subset_union_right
    exact ((hf j).mono hi le_rfl).mul ((hg j).mono hj le_rfl)

end DyadicRank.StoredCut

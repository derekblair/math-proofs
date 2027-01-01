import MathProofs.DyadicRank.StoredCutExpand

/-! Keep the purchased coordinates accessible individually so a
small rectangle can recover each strip entry by a dot product. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset Hier
open scoped Classical
variable {I K V : Type} [CommRing K] {m p R : ℕ} {s t : Finset V} {c : V → ℕ}

theorem directShore (d : Fin m → ℕ) (f : (i : Fin m) → Fin (d i) → V → Scalar I K)
    (hm : m ≤ p) (hd : ∀ i, d i ≤ R) (hf : ∀ i j, ∀ x ∈ s, Can ∅ (c x) (f i j x)) :
    ∃ W : Pool I, W.card ≤ (∑ x ∈ s, c x)*(p*R) ∧
      ∀ x ∈ s, ∀ i j, Can (∅ ∪ W) 0 (f i j x) := by
  rw [sum_mul]
  refine pool (I := I) ∅ s (fun x U => ∀ i j, Can U 0 (f i j x)) (fun x => c x*(p*R))
    (fun _ _ _ hsub hx i j => (hx i j).mono hsub le_rfl) ?_
  intro x hx
  obtain ⟨W,hw,he⟩ := rowStock d (fun i j => f i j x) hd (fun i j => hf i j x hx)
  exact ⟨W,hw.trans ((Nat.mul_le_mul_right _ hm).trans_eq (by ring)),he⟩

theorem directDot {U : Pool I} (w : Strip V (Scalar I K)) (x y : V) (hw : w.length ≤ R)
    (hx : ∀ i, Can U 0 ((w.get i).1 x)) (hy : ∀ i, Can U 0 ((w.get i).2 y)) :
    Can U (1+2*R) (entry w x y) := by
  have he : entry w x y = ∑ i : Fin w.length, (w.get i).1 x * (w.get i).2 y := by
    rw [← Fin.sum_ofFn]
    simpa only [entry,List.ofFn_get,Function.comp_def] using
      congrArg List.sum (List.map_ofFn (f := w.get) (g := fun t => t.1 x * t.2 y))
  rw [he]
  have ht := total univ (fun i => (w.get i).1 x * (w.get i).2 y)
    (fun i _ => (hx i).mul (hy i))
  rw [card_univ,Fintype.card_fin] at ht
  exact ht.raise (by omega)

theorem directPoint {U : Pool I} (a : Rect V (Scalar I K)) (x y : V)
    (hl : a.length ≤ p) (hd : ∀ i, (a.get i).length ≤ R)
    (hx : ∀ i j, Can U 0 (((a.get i).get j).1 x))
    (hy : ∀ i j, Can U 0 (((a.get i).get j).2 y)) :
    Can U (1+p*(2*R+2)) (point a x y) := by
  have he : point a x y = ∏ i : Fin a.length, entry (a.get i) x y := by
    rw [← Fin.prod_ofFn]
    simpa only [point,List.ofFn_get,Function.comp_def] using
      congrArg List.prod (List.map_ofFn (f := a.get) (g := fun w => entry w x y))
  rw [he]
  have ht := times univ (fun i => entry (a.get i) x y)
    (fun i _ => directDot _ x y (hd i) (hx i) (hy i))
  rw [card_univ,Fintype.card_fin] at ht
  refine ht.raise (Nat.add_le_add_left ?_ 1)
  exact Nat.mul_le_mul hl (by omega)

theorem directStock (a : Rect V (Scalar I K)) (hl : a.length ≤ p)
    (hw : ∀ w ∈ a, w.length ≤ R ∧ Priced s t c w) :
    ∃ W : Pool I, W.card ≤ ((∑ x ∈ s, c x)+(∑ y ∈ t, c y))*(p*R) ∧
      ∀ x ∈ s, ∀ y ∈ t, Can (∅ ∪ W) (1+p*(2*R+2)) (point a x y) := by
  let d := fun i : Fin a.length => (a.get i).length
  have hd (i : Fin a.length) : d i ≤ R := (hw _ (List.get_mem a i)).1
  obtain ⟨X,hx,hf⟩ := directShore (s := s) (c := c) d
    (fun i k => ((a.get i).get k).1) hl hd
    (fun i k => ((hw _ (List.get_mem a i)).2 _ (List.get_mem (a.get i) k)).1)
  obtain ⟨Y,hy,hg⟩ := directShore (s := t) (c := c) d
    (fun i k => ((a.get i).get k).2) hl hd
    (fun i k => ((hw _ (List.get_mem a i)).2 _ (List.get_mem (a.get i) k)).2)
  refine ⟨X ∪ Y,(card_union_le _ _).trans ((Nat.add_le_add hx hy).trans_eq ?_),?_⟩
  · rw [add_mul]
  · intro x hxs y hyt
    have hi : ∅ ∪ X ⊆ ∅ ∪ (X ∪ Y) := union_subset_union (Subset.refl _) subset_union_left
    have hj : ∅ ∪ Y ⊆ ∅ ∪ (X ∪ Y) := union_subset_union (Subset.refl _) subset_union_right
    exact directPoint a x y hl hd (fun i j => (hf x hxs i j).mono hi le_rfl)
      (fun i j => (hg y hyt i j).mono hj le_rfl)

end DyadicRank.StoredCut

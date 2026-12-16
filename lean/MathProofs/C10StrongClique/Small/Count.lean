import MathProofs.C10StrongClique.Small.Barrier
import MathProofs.C10StrongClique.Density

/-! Sum edge budgets over the pieces of a matching decomposition.
The exceptional five-vertex complete graph at cap four would exhaust
the degrees of its vertices, excluding every other selected edge. -/

namespace C10Profile.Barrier
open Finset SimpleGraph

variable {V : Type} [Fintype V] {H G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}

theorem induced_cap (cap : ∀ x, H.degree x ≤ d) (S : Set V) [DecidablePred (· ∈ S)]
    (x : S) : (H.induce S).degree x ≤ d := by
  classical
  rw [← card_neighborFinset_eq_degree,← card_map (f := Function.Embedding.subtype (· ∈ S)),
    map_neighborFinset_induce]
  exact (card_le_card inter_subset_left).trans ((H.card_neighborFinset_eq_degree _).trans_le
    (cap _))

theorem sum_bound {I : Type} [Fintype I] (R : Finset V) (F : I → Finset V)
    (cap : ∀ x, H.degree x ≤ d)
    (pieces : ∀ ⦃x y⦄, H.Adj x y → x ∈ R ∨ y ∈ R ∨ ∃ i, x ∈ F i ∧ y ∈ F i)
    [DecidableEq V] :
    H.edgeFinset.card ≤ R.card*d + ∑ i, (H.induce (F i : Set V)).edgeFinset.card := by
  let A := R.biUnion fun x => H.incidenceFinset x
  let B (i : I) := (H.induce (F i : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  have inc : H.edgeFinset ⊆ A ∪ univ.biUnion B := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (mem_edgeFinset.mp he)
      rcases pieces h with a|b|⟨i,a,b⟩
      · exact mem_union_left _ (mem_biUnion.mpr ⟨x,a,mem_incidenceFinset.mpr
          (H.mk'_mem_incidenceSet_left_iff.mpr h)⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨y,b,mem_incidenceFinset.mpr
          (H.mk'_mem_incidenceSet_right_iff.mpr h)⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
          ⟨s((⟨x,a⟩ : F i),(⟨y,b⟩ : F i)),mem_edgeFinset.mpr
            ((H.induce (F i : Set V)).mem_edgeSet.mpr h),rfl⟩⟩)
  exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_biUnion_le_card_mul _ _ _ fun v _ => (H.card_incidenceFinset_eq_degree v).trans_le
      (cap _)) (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))))

theorem five [DecidableEq V] (sub : H ≤ G) (strong : StrongEdges G H)
    (cap : ∀ x, G.degree x ≤ 4) (big : 10 < H.edgeFinset.card)
    (S : Finset V) (n : S.card = 5) : (H.induce (S : Set V)).edgeFinset.card ≤ 9 := by
  let K := H.induce (S : Set V)
  by_contra! bad
  have full : K.edgeFinset = (⊤ : SimpleGraph (↥S)).edgeFinset := by
    apply eq_of_subset_of_card_le (edgeFinset_mono le_top)
    rw [card_edgeFinset_top_eq_card_choose_two,show Fintype.card (↥(S : Set V)) = 5 by simpa using n]
    exact bad
  have cl (x y) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : H.Adj x y := by
    let a : S := ⟨x,hx⟩
    let b : S := ⟨y,hy⟩
    have m : s(a,b) ∈ K.edgeFinset := by
      rw [full]
      exact mem_edgeFinset.mpr ((⊤ : SimpleGraph (↥S)).mem_edgeSet.mpr
        (fun e => ne (congrArg Subtype.val e)))
    exact K.mem_edgeSet.mp (mem_edgeFinset.mp m)
  have shut {x y} (hx : x ∈ S) (xy : G.Adj x y) : y ∈ S := by
    have inc : S.erase x ⊆ G.neighborFinset x := fun v hv =>
      (G.mem_neighborFinset _ _).mpr (sub (cl _ _ hx (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm))
    have eq := eq_of_subset_of_card_le inc (by
      rw [card_erase_of_mem hx,n,card_neighborFinset_eq_degree]; exact cap x)
    exact (mem_erase.mp (eq.symm ▸ ((G.mem_neighborFinset _ _).mpr xy) : y ∈ S.erase x)).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (S.erase a).card by rw [card_erase_of_mem ha]; omega)
  obtain ⟨ne,mb⟩ := mem_erase.mp hb
  have ab := cl _ _ ha mb ne.symm
  have inc : H.edgeFinset ⊆ K.edgeFinset.image (Sym2.map Subtype.val) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (mem_edgeFinset.mp he)
      have one : x ∈ S ∨ y ∈ S := by
        rcases strong ab h with t|t|t|t|t|t|t|t
        · exact .inl (t ▸ ha)
        · exact .inr (t ▸ ha)
        · exact .inl (t ▸ mb)
        · exact .inr (t ▸ mb)
        · exact .inl (shut ha t)
        · exact .inr (shut ha t)
        · exact .inl (shut mb t)
        · exact .inr (shut mb t)
      obtain ⟨sx,sy⟩ : x ∈ S ∧ y ∈ S := one.elim (fun h' => ⟨h',shut h' (sub h)⟩)
        (fun h' => ⟨shut h' (sub h).symm,h'⟩)
      exact mem_image.mpr ⟨s((⟨x,sx⟩ : S),(⟨y,sy⟩ : S)),mem_edgeFinset.mpr
        (K.mem_edgeSet.mpr h),rfl⟩
  have t := (card_le_card inc).trans card_image_le
  rw [full,card_edgeFinset_top_eq_card_choose_two,Fintype.card_coe,n] at t
  exact big.not_ge t

end C10Profile.Barrier

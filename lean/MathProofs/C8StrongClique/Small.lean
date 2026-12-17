import MathProofs.C8StrongClique.Profile
import MathProofs.C8StrongClique.C8SmallDegreeWitnesses
import MathProofs.C8StrongClique.C8DegreeSixWitness
import MathProofs.C8StrongClique.C8HairySevenWitness

namespace C8Profile
open C8Skeleton SimpleGraph Finset

/-- Looking out from a fixed edge also works when the host has triangles. -/
theorem smallUpper {V : Type} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ} (low : d ≤ 2)
    (sub : H ≤ G) (strong : StrongEdges G H) (cap : ∀ v, G.degree v ≤ d) :
    H.edgeFinset.card ≤ target d := by
  classical
  by_cases empty : H.edgeFinset = ∅
  · simp [empty]
  obtain ⟨edge,he⟩ := nonempty_iff_ne_empty.mpr empty
  induction edge using Sym2.inductionOn with
  | _ x y =>
    have xy := H.mem_edgeSet.mp (mem_edgeFinset.mp he)
    let side (a b : V) := ((G.neighborFinset a).erase b).biUnion (fun v => G.incidenceFinset v)
    have budget (a b : V) (ab : G.Adj a b) : (side a b).card ≤ (d-1)*d := by
      apply (card_biUnion_le_card_mul _ _ d (fun i _ => (G.card_incidenceFinset_eq_degree i).trans_le
        (cap i))).trans
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ab), card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (cap a) 1)
    have covers : H.edgeFinset ⊆ insert s(x,y) (side x y ∪ side y x) := by
      intro f
      induction f using Sym2.inductionOn with
      | _ u v =>
        intro hf
        have uv := H.mem_edgeSet.mp (mem_edgeFinset.mp hf)
        have hit (a b : V) (h : (G.Adj a u ∧ b ≠ u) ∨ (G.Adj a v ∧ b ≠ v)) :
            s(u,v) ∈ side a b := by
          apply mem_biUnion.mpr
          rcases h with ⟨h,n⟩ | ⟨h,n⟩
          · exact ⟨u,mem_erase.mpr ⟨n.symm,(G.mem_neighborFinset _ _).mpr h⟩,
              mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_left_iff.mpr (sub uv))⟩
          · exact ⟨v,mem_erase.mpr ⟨n.symm,(G.mem_neighborFinset _ _).mpr h⟩,
              mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_right_iff.mpr (sub uv))⟩
        rw [mem_insert,mem_union,Sym2.eq_iff]
        by_cases xu : x = u
        · by_cases yv : y = v
          · exact .inl (.inl ⟨xu.symm,yv.symm⟩)
          · exact .inr (.inl (hit x y (.inr ⟨xu.symm ▸ sub uv,yv⟩)))
        by_cases xv : x = v
        · by_cases yu : y = u
          · exact .inl (.inr ⟨yu.symm,xv.symm⟩)
          · exact .inr (.inl (hit x y (.inl ⟨xv.symm ▸ (sub uv).symm,yu⟩)))
        by_cases yu : y = u
        · exact .inr (.inr (hit y x (.inr ⟨yu.symm ▸ sub uv,xv⟩)))
        by_cases yv : y = v
        · exact .inr (.inr (hit y x (.inl ⟨yv.symm ▸ (sub uv).symm,xu⟩)))
        rcases strong xy uv with h|h|h|h|h|h|h|h
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · exact .inr (.inl (hit x y (.inl ⟨h,yu⟩)))
        · exact .inr (.inl (hit x y (.inr ⟨h,yv⟩)))
        · exact .inr (.inr (hit y x (.inl ⟨h,xu⟩)))
        · exact .inr (.inr (hit y x (.inr ⟨h,xv⟩)))
    have pos := (sub xy).degree_pos_left.trans_le (cap x)
    refine (card_le_card covers).trans ((card_insert_le _ _).trans ?_)
    have hu := card_union_le (side x y) (side y x)
    have bx := budget x y (sub xy)
    have by' := budget y x (sub xy).symm
    refine (Nat.add_le_add_right (hu.trans (Nat.add_le_add bx by')) 1).trans ?_
    have : 1 ≤ d := pos
    interval_cases d <;> decide

private theorem few_free {n : ℕ} (lt : n < 8) (G : SimpleGraph (Fin n)) : Free G := by
  intro h
  obtain ⟨⟨f,_⟩,inj⟩ := (cycleGraph_isContained_iff (by decide : 2 < 8)).mpr h
  have z := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_fin] at z
  omega

open C8HairySevenWitness in
theorem hairy_size (r : ℕ) : (graph r).edgeFinset.card = 21 + 7*r := by
  have all : (graph r).edgeFinset ⊆ univ.image (label (r := r)) := by
    intro f
    induction f using Sym2.inductionOn with
    | _ x y =>
      intro e
      have h := (graph r).mem_edgeSet.mp (mem_edgeFinset.mp e)
      apply mem_image.mpr
      rcases x with i | ⟨i,t⟩ <;> rcases y with j | ⟨j,u⟩
      · change i ≠ j at h
        rcases lt_or_gt_of_ne h with l | l
        · exact ⟨.inl ⟨(i,j),l⟩,mem_univ _,rfl⟩
        · exact ⟨.inl ⟨(j,i),l⟩,mem_univ _,Sym2.eq_swap⟩
      · change i = j at h
        subst j
        exact ⟨.inr (i,u),mem_univ _,rfl⟩
      · change i = j at h
        subst j
        exact ⟨.inr (i,t),mem_univ _,Sym2.eq_swap⟩
      · exact False.elim h
  apply le_antisymm _ (card_lower r)
  have ex : Fintype.card { p : Fin 7 × Fin 7 // p.1 < p.2 } = 21 := by decide +kernel
  simpa only [card_univ,Labels,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ex] using
    (card_le_card all).trans card_image_le

open C8HairySevenWitness in
set_option maxHeartbeats 0 in
theorem attained (d : ℕ) : target d ∈ sizes d := by
  match d with
  | 0 =>
    let G := (⊥ : SimpleGraph (Fin 1))
    exact ⟨Fin 1,inferInstance,G,G,inferInstance,inferInstance,le_rfl,
      by unfold StrongEdges; dsimp only [G]; decide +kernel, few_free (by decide) G,
      by dsimp only [G]; decide +kernel,by dsimp only [G]; decide +kernel⟩
  | 1 =>
    let G := (⊤ : SimpleGraph (Fin 2))
    exact ⟨Fin 2,inferInstance,G,G,inferInstance,inferInstance,le_rfl,
      by unfold StrongEdges; dsimp only [G]; decide +kernel, few_free (by decide) G,
      by dsimp only [G]; decide +kernel,by dsimp only [G]; decide +kernel⟩
  | 2 =>
    let G := cycleGraph 5
    exact ⟨Fin 5,inferInstance,G,G,inferInstance,inferInstance,le_rfl,
      by unfold StrongEdges; dsimp only [G]; decide +kernel, few_free (by decide) G,
      by dsimp only [G]; decide +kernel,by dsimp only [G]; decide +kernel⟩
  | 3 =>
    exact ⟨Fin 7,inferInstance,C8DegreeThreeWitness.G,C8DegreeThreeWitness.H,inferInstance,inferInstance,C8DegreeThreeWitness.sub,
      fun a b c d => C8DegreeThreeWitness.pairwise_strong a b c d,C8DegreeThreeWitness.c8_free,
      C8DegreeThreeWitness.cap,C8DegreeThreeWitness.strong_card⟩
  | 4 =>
    exact ⟨Fin 9,inferInstance,C8DegreeFourWitness.G,C8DegreeFourWitness.H,inferInstance,inferInstance,C8DegreeFourWitness.sub,
      fun a b c d => C8DegreeFourWitness.pairwise_strong a b c d,C8DegreeFourWitness.c8_free,
      C8DegreeFourWitness.cap,C8DegreeFourWitness.strong_card⟩
  | 5 =>
    exact ⟨Fin 12,inferInstance,C8DegreeFiveWitness.G,C8DegreeFiveWitness.H,inferInstance,inferInstance,C8DegreeFiveWitness.sub,
      fun a b c d => C8DegreeFiveWitness.pairwise_strong a b c d,C8DegreeFiveWitness.c8_free,
      C8DegreeFiveWitness.cap,C8DegreeFiveWitness.strong_card⟩
  | 6 =>
    exact ⟨Fin 13,inferInstance,C8Deg6Witness.G,C8Deg6Witness.G,inferInstance,inferInstance,le_rfl,
      fun a b c d => C8Deg6Witness.strong_edges a b c d,C8Deg6Witness.c8_free,C8Deg6Witness.cap,C8Deg6Witness.card⟩
  | n+7 =>
    refine ⟨V (n+1),inferInstance,graph (n+1),graph (n+1),inferInstance,inferInstance,le_rfl,
      fun a b c d => strong (n+1) a b c d,c8_free _,fun v => (degree_bound _ v).trans (by omega),?_⟩
    rw [hairy_size,tail_eq (by omega)]
    omega

end C8Profile

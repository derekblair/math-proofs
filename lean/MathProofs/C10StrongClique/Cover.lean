import MathProofs.C10StrongClique.Pentagon
import MathProofs.C10StrongClique.Small.Budget

/-! A cover with at least five vertices and sufficiently small total slack forces a ten-cycle. -/

namespace C10Profile.Common
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem allocation {d a : ℕ} (R : Finset V)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ R ∨ y ∈ R) (sub : H ≤ G)
    (cap : ∀ x, G.degree x ≤ d) (large : R.card * d ≤ H.edgeFinset.card + a) :
    let K := G.induce (R : Set V)
    ∃ D : R → ℕ, K.edgeFinset.card + ∑ v, D v ≤ a ∧
      ∀ v : R, (ext H R v).card + K.degree v + D v = d := by
  let K := G.induce (R : Set V)
  let N (x : R) := ext H R x
  let A := K.edgeFinset.image (Sym2.map Subtype.val)
  let B := (univ.sigma N).image fun t => s(t.1.val,t.2)
  have hit (x y : V) (h : H.Adj x y) (hx : x ∈ R) : s(x,y) ∈ A ∪ B := by
    by_cases hy : y ∈ R
    · exact mem_union_left _ (mem_image.mpr
        ⟨s((⟨x,hx⟩ : R),(⟨y,hy⟩ : R)),mem_edgeFinset.mpr (K.mem_edgeSet.mpr (sub h)),rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨⟨⟨x,hx⟩,y⟩,mem_sigma.mpr ⟨mem_univ _,
        mem_sdiff.mpr ⟨(H.mem_neighborFinset _ _).mpr h,hy⟩⟩,rfl⟩)
  have incl : H.edgeFinset ⊆ A ∪ B := by
    intro f
    induction f using Sym2.inductionOn with
    | _ x y =>
      intro hf
      have h := H.mem_edgeSet.mp (mem_edgeFinset.mp hf)
      rcases cover h with a|a
      · exact hit _ _ h a
      · rw [Sym2.eq_swap]; exact hit _ _ h.symm a
  have bc : B.card ≤ ∑ x, (N x).card := card_image_le.trans (by rw [card_sigma])
  have high := (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add (show A.card ≤ K.edgeFinset.card from card_image_le) bc))
  have budget (x : R) : (N x).card + K.degree x ≤ d := by
    have m : (K.neighborFinset x).image Subtype.val ⊆ G.neighborFinset x ∩ R := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((K.mem_neighborFinset _ _).mp hw),
        w.property⟩
    have u := card_le_card m
    rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree] at u
    have l : N x ⊆ G.neighborFinset x \ R :=
      sdiff_subset_sdiff (fun _ h => (G.mem_neighborFinset _ _).mpr
        (sub ((H.mem_neighborFinset _ _).mp h))) Subset.rfl
    apply (Nat.add_le_add (card_le_card l) u).trans
    rw [card_sdiff_add_card_inter,card_neighborFinset_eq_degree]
    exact cap _
  let D (x : R) := d - ((N x).card + K.degree x)
  have eq : ∑ x, ((N x).card + K.degree x + D x) = R.card * d := by
    have h (x : R) : (N x).card + K.degree x + D x = d :=
      Nat.add_sub_of_le (budget x)
    simp [h]
  rw [sum_add_distrib,sum_add_distrib,sum_degrees_eq_twice_card_edges] at eq
  exact ⟨D,show K.edgeFinset.card + ∑ v, D v ≤ a by omega,fun v => Nat.add_sub_of_le (budget v)⟩

theorem slack {d a : ℕ} (R : Finset V)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ R ∨ y ∈ R) (sub : H ≤ G)
    (cap : ∀ x, G.degree x ≤ d) (large : R.card * d ≤ H.edgeFinset.card + a) :
    (G.induce (R : Set V)).edgeFinset.card ≤ a ∧ ∀ x ∈ R, d - a ≤ (ext H R x).card := by
  let K := G.induce (R : Set V)
  obtain ⟨D,b,h⟩ := allocation R cover sub cap large
  change K.edgeFinset.card + ∑ v, D v ≤ a at b
  refine ⟨show K.edgeFinset.card ≤ a by omega,?_⟩
  intro x hx
  let v : R := ⟨x,hx⟩
  have small : D v ≤ ∑ w, D w := single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (mem_univ v)
  have few : K.degree v ≤ K.edgeFinset.card := by
    rw [← card_incidenceFinset_eq_degree]; exact card_le_card (K.incidenceFinset_subset _)
  have eq : (ext H R x).card + K.degree v + D v = d := h v
  omega

theorem tight {d a : ℕ} (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ x, G.degree x ≤ d) (R : Finset V) (size : 5 ≤ R.card)
    (c : ∀ ⦃x y⦄, H.Adj x y → x ∈ R ∨ y ∈ R) (large : R.card * d ≤ H.edgeFinset.card + a)
    (few : a ≤ 2) (enough : 8 ≤ d - a) : False := by
  obtain ⟨inside,spokes⟩ := slack R c sub cap large
  obtain ⟨v,gap⟩ := pentagon (G.induce (R : Set V)) (inside.trans few) (by simpa using size)
  let p : Fin 5 ↪ V := v.trans (Function.Embedding.subtype _)
  have mem (i) : p i ∈ R := (v i).property
  let S (i : Fin 5) := ext G R (p i) ∩ ext G R (p (i+1))
  have big (i) : 5 ≤ (S i).card :=
    many (r := 5) sub strong free
      (fun e => (show ∀ i : Fin 5, i ≠ i+1 by decide) i (p.injective e)) (gap i)
      (enough.trans (spokes _ (mem i))) (enough.trans (spokes _ (mem (i+1))))
  obtain ⟨q,hq⟩ := transversal S big
  apply alternating free p q
  · exact fun i j e => (mem_sdiff.mp (mem_inter.mp (hq j)).1).2 (e ▸ mem i)
  intro i
  obtain ⟨a,b⟩ := mem_inter.mp (hq i)
  exact ⟨(G.mem_neighborFinset _ _).mp (mem_sdiff.mp a).1,
    (G.mem_neighborFinset _ _).mp (mem_sdiff.mp b).1⟩

omit [DecidableEq V] in
theorem six_cover (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ x, G.degree x ≤ 11) (cover : Cover H 6) : H.edgeFinset.card ≤ 63 := by
  classical
  by_contra! large
  obtain ⟨R,size,c⟩ := cover
  exact tight (a := 2) sub strong free cap R (by omega) c (by omega) le_rfl (by decide)

omit [DecidableEq V] in
theorem five_cover (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ x, G.degree x ≤ 8) (cover : Cover H 5) : H.edgeFinset.card ≤ 39 := by
  classical
  by_contra! large
  obtain ⟨R,size,c⟩ := cover
  exact tight (a := 0) sub strong free cap R (by omega) c (by omega) (by decide) le_rfl

end C10Profile.Common

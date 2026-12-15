import MathProofs.Sheehan.SixCut
import MathProofs.Sheehan.FourCutSwitching

/-!
# Rerouting a Hamilton cycle through a single complementary cycle

Suppose a cycle disjoint from R has vertex set X and R crosses between
X and its complement only twice or four times. Closing the red paths on
X by the pairing from outside adds one or two edges. Thomason's pair
parity gives another decomposition keeping all these artificial edges
together. The resulting rerouting leaves R unchanged outside X.
-/

namespace Sheehan.SmallBoundary

open Finset Multigraph
open scoped Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
private lemma loopFree {r : ℕ} (hr : 0 < r) (hr' : r ≤ 2) (G : Multigraph V E)
    (hV : 3 ≤ Fintype.card V) (p : Fin (2*r) → V) (P Q : PerfMatch (2*r)) (S : Finset E)
    (hp : G.IsPathCover p P S) (hc : P.MatchConnected Q) : IsLoopFree p Q := by
  rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
  · intro i he
    have hall : ∀ k, p k = p i := by
      intro k
      have hn := Q.ne_self i
      rcases (show k = i ∨ k = Q.mate i by omega) with rfl | rfl
      · rfl
      · exact he.symm
    have hd := hp.1 (p i)
    have hm : portMult p (p i) = 2 := by simp [portMult, hall]
    have hz : G.deg S (p i) = 0 := by omega
    obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) (p i)
    obtain ⟨j, hj⟩ := hp.2.2 y
    rw [hall j] at hj
    obtain ⟨w⟩ := hj.symm
    cases w with
    | nil => exact hy rfl
    | cons h _ =>
      obtain ⟨e, heS, hend⟩ := (G.adj_toSimpleGraph_iff S _ _).mp h
      exact G.deg_eq_zero_iff.mp hz e heS (by simp [hend])
  · intro i he
    have heq : P.mate i = Q.mate i := hp.pair_of_coincident (Q.ne_self i).symm he
    apply (PerfMatch.matchConnected_fin4_iff P Q).mp hc
    rcases FourCut.perfMatch4_cases P with rfl | rfl | rfl <;>
      rcases FourCut.perfMatch4_cases Q with rfl | rfl | rfl <;>
      first | rfl | exact False.elim ((by decide : ∀ k, _ ≠ _) i heq)

/-- A cover complementary to a Hamilton cycle can be exchanged while
keeping the outside matching fixed if there are at most two paths. -/
theorem reroute {r : ℕ} (hr : 0 < r) (hr' : r ≤ 2) (G : Multigraph V E)
    (hV : 3 ≤ Fintype.card V) (p : Fin (2*r) → V) (P Q : PerfMatch (2*r)) (S : Finset E)
    (hp : G.IsPathCover p P S) (hc : P.MatchConnected Q) (hb : G.IsHamiltonCycle Sᶜ) :
    ∃ (T : Finset E) (P' : PerfMatch (2*r)), T ≠ S ∧ G.IsPathCover p P' T ∧
      P'.MatchConnected Q := by
  have hf := loopFree hr hr' G hV p P Q S hp hc
  let H := G.completeSide p Q hf
  let A : Finset (Sum E {e // e ∈ Q.pairs}) :=
    (univ : Finset {e // e ∈ Q.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩
  let C := S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A
  let D : Finset (Sum E {e // e ∈ Q.pairs}) := Sᶜ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hC : H.IsHamiltonCycle C :=
    (G.completeSide_isHamiltonCycle_iff hr p Q hf S).mpr ⟨P, hp, hc⟩
  have hD : H.IsHamiltonCycle D := by
    refine ⟨?_, fun v => by rw [G.deg_completeSide_internal p Q hf Sᶜ v]; exact hb.2 v⟩
    have : Nonempty V := hb.1.nonempty
    refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨w⟩ := hb.1 x y
    induction w with
    | nil => exact .refl _
    | @cons u v z huv _ ih =>
      obtain ⟨e, he, hend⟩ := (G.adj_toSimpleGraph_iff Sᶜ u v).mp huv
      have h : (H.toSimpleGraph D).Adj u v := ⟨Sum.inl e, mem_map.mpr ⟨e, he, rfl⟩, hend⟩
      exact h.reachable.trans ih
  have hd : D = Cᶜ := by
    ext x
    cases x <;> simp [D, C, A]
  have hpart : H.IsOrderedHamDecomp C D :=
    ⟨by rw [hd]; exact disjoint_compl_right, by rw [hd]; exact sup_compl_eq_top, hC, hD⟩
  have hreg : H.IsFourRegular := by
    intro v
    rw [← hpart.2.1, H.deg_union_of_disjoint hpart.1, hC.2 v, hD.2 v]
  have hA : A.card ≤ 2 := by simpa [A, PerfMatch.card_pairs] using hr'
  obtain ⟨U, hAU, hUC, hu⟩ := exists_subsuperset_card_eq (show A ⊆ C from subset_union_right)
    hA (by rw [hC.card_eq]; omega)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hu
  obtain ⟨C',D',hpart',ha,hb',hne⟩ :=
    H.exists_second_hamDecomp_same hreg hV hab hpart (hUC (by simp)) (hUC (by simp))
  have hac : A ⊆ C' := hAU.trans (insert_subset ha (singleton_subset_iff.mpr hb'))
  let T : Finset E := univ.filter fun e => Sum.inl e ∈ C'
  have hT : T.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A = C' := by
    ext x
    cases x with
    | inl e => simp [T, A]
    | inr e => simp [A, show Sum.inr e ∈ C' from hac (by simp [A])]
  obtain ⟨P', hp', hc'⟩ := (G.completeSide_isHamiltonCycle_iff hr p Q hf T).mp
    (hT.symm ▸ hpart'.2.2.1)
  refine ⟨T, P', ?_, hp', hc'⟩
  intro heq
  rw [heq] at hT
  have he : C = C' := hT
  have he' : D = D' := by
    rw [hd, he]
    ext x
    exact mem_compl.trans ⟨fun hx => (mem_union.mp (hpart'.2.1.symm ▸ mem_univ x)).resolve_left hx,
      fun hx hx' => disjoint_left.mp hpart'.1 hx' hx⟩
  exact hne (by rw [he, he'])

end Sheehan.SmallBoundary

namespace Sheehan

open Finset Multigraph
open scoped Classical

/-- One disjoint cycle is sufficient. No regularity condition on the
ambient simple graph or cycle condition on the opposite side is needed. -/
theorem hamilton_reroute_small_boundary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R B : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R) (hB : IsCycleOn G X B) (hdisj : Disjoint R B)
    (hy : Xᶜ.Nonempty) (hsmall : (R ∩ cutEdges G X).card ≤ 4) :
    ∃ H, IsHamiltonCycleEdges G H ∧ H ≠ R ∧
      H ∩ cutEdges G X = R ∩ cutEdges G X ∧ H ∩ internalEdges G Xᶜ = R ∩ internalEdges G Xᶜ := by
  obtain ⟨hp, he⟩ := FourCut.hamilton_cut_size G hR hB.1 hy
  let r := (R ∩ cutEdges G X).card / 2
  have hr : 0 < r := by unfold r; omega
  have hr' : r ≤ 2 := by unfold r; omega
  have hcut : (R ∩ cutEdges G X).card = 2*r := by unfold r; omega
  have hcut_equiv : Fintype.card {e : Sym2 V // e ∈ R ∩ cutEdges G X} = 2*r := by
    rw [Fintype.card_coe]; exact hcut
  let eCut : Fin (2*r) ≃ {e : Sym2 V // e ∈ R ∩ cutEdges G X} :=
    (Fintype.equivFinOfCardEq hcut_equiv).symm
  -- For each cut edge `k : Fin (2*r)`, extract its unique endpoint `pX k ∈ X` and `pY k ∈ Xᶜ`.
  have hcut_ends : ∀ k : Fin (2*r), ∃ (x : {v : V // v ∈ X}) (y : {v : V // v ∈ Xᶜ}),
      (eCut k).1 = s(x.1, y.1) := by
    intro k
    have heK := (mem_inter.mp (eCut k).2).2
    rcases (mem_filter.mp heK).2 with ⟨⟨x, hxX, hxe⟩, ⟨y, hyY, hye⟩⟩
    have heG : (eCut k).1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp heK).1
    have hend := (Multigraph.ofSimpleGraph G).ends_eq_mk_other ⟨(eCut k).1, heG⟩ x hxe
    change (eCut k).1 = s(x, _) at hend
    have hxy : x ≠ y := fun h => (mem_compl.mp hyY) (h ▸ hxX)
    have hother : (Multigraph.ofSimpleGraph G).other ⟨(eCut k).1, heG⟩ x hxe = y := by
      rw [hend, Sym2.mem_iff] at hye
      exact (hye.resolve_left hxy.symm).symm
    exact ⟨⟨x, hxX⟩, ⟨y, hyY⟩, by rw [hend, hother]⟩
  let pX : Fin (2*r) → {v : V // v ∈ X} := fun k => Classical.choose (hcut_ends k)
  let pY : Fin (2*r) → {v : V // v ∈ Xᶜ} := fun k => Classical.choose (Classical.choose_spec (hcut_ends k))
  have hp_eq : ∀ k : Fin (2*r), (eCut k).1 = s((pX k).1, (pY k).1) := fun k =>
    Classical.choose_spec (Classical.choose_spec (hcut_ends k))
  have hc_edge : ∀ k : Fin (2*r), s((pX k).1, (pY k).1) ∈ G.edgeSet := fun k => by
    rw [← hp_eq k]; exact SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (mem_inter.mp (eCut k).2).2).1
  have hc_inj : Function.Injective (fun k : Fin (2*r) => s((pX k).1, (pY k).1)) := by
    intro a b h
    exact eCut.injective (Subtype.ext ((hp_eq a).trans (h.trans (hp_eq b).symm)))
  have hcut_img : R ∩ cutEdges G X = univ.image fun k : Fin (2*r) => s((pX k).1, (pY k).1) := by
    ext e
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro he; exact ⟨eCut.symm ⟨e, he⟩, by rw [← hp_eq, Equiv.apply_symm_apply]⟩
    · rintro ⟨k, rfl⟩; rw [← hp_eq k]; exact (eCut k).2
  let EX := (R ∩ internalEdges G X) ∪ B
  let EY := R ∩ internalEdges G Xᶜ
  have sx : EX ⊆ internalEdges G X := union_subset inter_subset_right hB.2.1
  have sy : EY ⊆ internalEdges G Xᶜ := inter_subset_right
  obtain ⟨x, hx⟩ := hB.1
  obtain ⟨y, hy⟩ := hy
  let vx : {v // v ∈ X} := ⟨x,hx⟩
  let vy : {v // v ∈ Xᶜ} := ⟨y,hy⟩
  let GX := sideMultigraph G X EX sx vx
  let U := univ.filter fun e : {e // e ∈ EX} => e.val ∈ R
  let W := univ.filter fun e : {e // e ∈ EY} => e.val ∈ R
  obtain ⟨P, Q, hP, hQ, hc⟩ := restrict_isHamiltonCycleEdges hr G X EX EY sx sy vx vy
    pX pY hc_inj hR hcut_img subset_union_left (Subset.refl _)
  have hblue : GX.IsHamiltonCycle Uᶜ := by
    have hU : Uᶜ = univ.filter fun e : {e // e ∈ EX} => e.val ∈ B := by
      ext e
      simp only [U, mem_compl, mem_filter, mem_univ, true_and]
      constructor
      · intro hn
        exact (mem_union.mp e.property).resolve_left fun he => hn (mem_inter.mp he).1
      · exact fun he hr => disjoint_left.mp hdisj hr he
    rw [hU]
    exact hB.isHamiltonCycle_side vx subset_union_right
  obtain ⟨T, P', hne, hP', hc'⟩ := SmallBoundary.reroute hr hr' GX
    (by rw [Fintype.card_coe]; exact hB.card_ge_three) pX P Q U hP hc hblue
  let L := T.map ⟨Subtype.val, Subtype.val_injective⟩
  let J := W.map ⟨Subtype.val, Subtype.val_injective⟩
  let H := L ∪ J ∪ (R ∩ cutEdges G X)
  have hh : IsHamiltonCycleEdges G H ∧ H ∩ cutEdges G X = R ∩ cutEdges G X := by
    unfold H
    rw [hcut_img]
    exact splice_pathCovers hr G X EX EY sx sy vx vy pX pY hc_edge hc_inj hP' hQ hc'
  have hJ : J = EY := by
    ext e
    constructor
    · intro he
      obtain ⟨a, _, rfl⟩ := mem_map.mp he
      exact a.property
    · intro he
      exact mem_map.mpr ⟨⟨e,he⟩, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp he).1⟩, rfl⟩
  have hsep : Disjoint (internalEdges G X) (internalEdges G Xᶜ) := by
    apply disjoint_left.mpr
    intro e he hf
    induction e using Sym2.ind with
    | _ a b => exact mem_compl.mp ((mem_filter.mp hf).2 a (by simp)) ((mem_filter.mp he).2 a (by simp))
  have hL : L ⊆ internalEdges G X := by
    intro e he
    obtain ⟨a, _, rfl⟩ := mem_map.mp he
    exact sx a.property
  refine ⟨H, hh.1, ?_, hh.2, ?_⟩
  · intro heq
    apply hne
    ext e
    have hi := sx e.property
    have hnj : e.val ∉ J := by
      rw [hJ]
      exact fun he => disjoint_left.mp hsep hi (mem_inter.mp he).2
    have hnk : e.val ∉ cutEdges G X := by
      intro hk
      obtain ⟨v, hv, hv'⟩ := (mem_filter.mp hk).2.2
      exact mem_compl.mp hv ((mem_filter.mp hi).2 v hv')
    have ht : e.val ∈ L ↔ e ∈ T := by
      constructor
      · intro hl
        obtain ⟨a, ha, h⟩ := mem_map.mp hl
        exact (Subtype.ext h : a = e) ▸ ha
      · exact fun h => mem_map.mpr ⟨e,h,rfl⟩
    simp only [U, mem_filter, mem_univ, true_and]
    conv_rhs => rw [← heq]
    simp [H, hnj, hnk, ht]
  · ext e
    constructor
    · intro he
      obtain ⟨hm, hi⟩ := mem_inter.mp he
      rcases mem_union.mp hm with hl | hk
      · have hj := (mem_union.mp hl).resolve_left fun h => disjoint_left.mp hsep (hL h) hi
        rwa [hJ] at hj
      · exact mem_inter.mpr ⟨(mem_inter.mp hk).1, hi⟩
    · intro he
      exact mem_inter.mpr ⟨mem_union_left _ (mem_union_right _ (hJ.symm ▸ he)), (mem_inter.mp he).2⟩

end Sheehan

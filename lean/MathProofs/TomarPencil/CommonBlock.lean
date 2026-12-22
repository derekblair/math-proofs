import MathProofs.TomarPencil.ResidualCover

/-! Restrict a successful cover to the spreads on the common marked
block. Exactly nine candidates occur. They must cover every pair
incident to this block and every target within a mixed square, without
reusing even a pair outside these requirements. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}

namespace TD.Skeleton
variable {S : T.Skeleton} {U V : Finset P} {D : Finset (Finset P)} {o : P}
  {t : L} {F : Finset (Finset L)}

theorem at_most_nine (u : U ∈ S.cols) (v : V ∈ S.cols) (ne : U ≠ V)
    (a : o ∈ S.axisPts) (g : t ∈ S.bundle U o)
    (sub : F ⊆ S.candidates) (h : S.Separate F) (onLine : ∀ R ∈ F, t ∈ S.complete R) :
    F.card ≤ 9 := by
  let other := (S.axisPts.erase o).biUnion (S.bundle V)
  have bound : other.card ≤ 9 := by
    unfold other
    apply card_biUnion_le.trans
    rw [sum_congr rfl (fun b hb => S.bundle_card v (mem_erase.mp hb).2),sum_const,
      card_erase_of_mem a,S.axis_card]
    decide
  have use (R) (r : R ∈ F) : ∃ s ∈ other, (t,s) ∈ pairsOf (S.complete R) := by
    obtain ⟨b,hb,s,j,p⟩ := S.one_per_column (sub r) v
    have n := S.split_axis (sub r) u v ne a hb (onLine _ r) g j p
    exact ⟨s,mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨n.symm,hb⟩,p⟩,
      pair_iff.mpr ⟨onLine _ r,j,S.split_blocks u v ne a g p⟩⟩
  let f : ↥F → ↥other := fun R => ⟨(use R R.property).choose,(use R R.property).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro A B eq
    apply Subtype.ext
    have left : (t,(f A).val) ∈ pairsOf (S.complete A) := (use A A.property).choose_spec.2
    rw [eq] at left
    exact h _ A.property _ B.property _ left (use B B.property).choose_spec.2
  have le := Fintype.card_le_of_injective f inj
  simpa using le.trans (show Fintype.card ↥other ≤ 9 by simpa using bound)

/-- The 54 pairs of an unblocked common-column symbol and an extra
symbol specify rows that must occur with the marked block. -/
theorem at_least_nine (u : U ∈ S.cols) (a : o ∈ S.axisPts) (g : t ∈ S.bundle U o)
    (sub : F ⊆ S.candidates)
    (cover : ∀ l, (l,t) ∈ S.targets → ∃ R ∈ F, l ∈ S.complete R) :
    9 ≤ F.card := by
  classical
  obtain ⟨ne,c⟩ := mem_erase.mp u
  obtain ⟨line,nt,_,aff,sz⟩ := S.in_bundle u a g
  let marks (l : L) := (T.symbols l ∩ U) ×ˢ (T.symbols l ∩ S.extra)
  let rows := F.biUnion fun R => R
  have h : (U \ S.block t) ×ˢ S.extra ⊆ rows.biUnion marks := by
    rintro ⟨x,y⟩ m
    obtain ⟨i,j⟩ := mem_product.mp m
    obtain ⟨hx,nx⟩ := mem_sdiff.mp i
    obtain ⟨l,⟨r,b,d⟩,_⟩ := T.orthogonal _ c _ S.column ne _ hx _ j
    have dis : Disjoint (S.block l) (S.block t) := by
      apply disjoint_left.mpr
      intro z v w
      have out : z ∉ S.axisPts := disjoint_left.mp
        (mem_filter.mp (show l ∈ S.lines.filter fun m =>
          Disjoint (S.block m) (S.block S.axis) from S.trans ▸ r)).2 v
      rw [S.trace _ r] at v
      have e := (card_eq_one_iff_existsUnique.mp (T.one _ r _ c)).unique
        (mem_inter.mpr ⟨b,hx⟩) (mem_inter.mpr ⟨(mem_inter.mp v).1,aff (mem_sdiff.mpr ⟨w,out⟩)⟩)
      exact nx (e.symm ▸ w)
    have target : (l,t) ∈ S.targets := by
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨S.row_line r,line⟩,dis⟩,?_⟩
      intro k
      obtain ⟨_,_,e⟩ := mem_biUnion.mp k
      exact nt (mem_filter.mp ((mem_insert.mp (pair_iff.mp e).2.1).resolve_left
        (mem_filter.mp g).2.1)).1
    obtain ⟨R,f,k⟩ := cover _ target
    exact mem_biUnion.mpr ⟨l,mem_biUnion.mpr ⟨R,f,complete_row k r⟩,
      mem_product.mpr ⟨mem_inter.mpr ⟨b,hx⟩,mem_inter.mpr ⟨d,j⟩⟩⟩
  have one (l) (i : l ∈ rows) : (marks l).card = 1 := by
    obtain ⟨R,f,k⟩ := mem_biUnion.mp i
    have r := (S.row_set (sub f)).1 k
    unfold marks
    rw [card_product,T.one _ r _ c,T.one _ r _ S.column]
  have b := (card_le_card h).trans card_biUnion_le
  have k := card_sdiff_add_card_inter U (S.block t)
  rw [inter_comm,sz,T.nine _ c] at k
  rw [card_product,T.nine _ S.column,sum_congr rfl one,sum_const,smul_eq_mul,mul_one] at b
  have z : rows.card ≤ ∑ R ∈ F, R.card := by unfold rows; exact card_biUnion_le
  rw [sum_congr rfl (fun R i => (S.row_set (sub i)).2),sum_const,smul_eq_mul] at z
  omega

def Packing (S : T.Skeleton) (U : Finset P) (D : Finset (Finset P)) (o : P) (F : Finset (Finset L)) : Prop :=
  ∃ t ∈ S.bundle U o, (∀ Y ∈ D, S.weight Y t = 3) ∧
    F ⊆ S.candidates ∧ F.card = 9 ∧ S.Separate F ∧ (∀ R ∈ F, t ∈ S.complete R) ∧
      (∀ l, (l,t) ∈ S.targets → ∃ R ∈ F, l ∈ S.complete R) ∧
      ∀ Q : S.Selection U D o, ∀ p ∈ Q.inside S.targets, ∃ R ∈ F,
        p ∈ pairsOf (S.complete R) ∧ (Q.pickup R).card = 2 ∧
          (Q.turn.pickup R).card = 2 ∧ (Q.turn.turn.pickup R).card = 2

theorem packing (n : ¬ S.Rejected) (p : T.Pieces S.extra U D) (a : o ∈ S.axisPts)
    (lines : ∀ Y ∈ D, ∀ V ∈ S.cols, S.Straight Y V o) :
    ∃ F, S.Packing U D o F ∧ ∀ pivot, (S.afterNine F pivot).Nonempty := by
  classical
  have u : U ∈ S.cols := mem_erase.mpr ⟨p.ne,p.common⟩
  obtain ⟨V,hv⟩ := card_pos.mp (show 0 < (S.cols.erase U).card by
    rw [card_erase_of_mem u,S.cols_card]; decide)
  obtain ⟨d,v⟩ := mem_erase.mp hv
  obtain ⟨I,i⟩ := card_pos.mp (show 0 < D.card by rw [p.card]; decide)
  obtain ⟨_,t,g,w⟩ := lines _ i _ u
  have all (Y) (j : Y ∈ D) : S.weight Y t = 3 := by
    by_cases k : I = Y
    · rwa [← k]
    rw [weight,S.meet_in u a g,← (p.parts _ i _ j k).1,← S.meet_in u a g]
    exact w
  obtain ⟨G,sub,bound,h,hit⟩ := unpack n
  let F := G.filter fun R => t ∈ S.complete R
  have fg : F ⊆ G := filter_subset _ _
  have sep : S.Separate F := fun R r A s => h R (fg r) A (fg s)
  have onLine : ∀ R ∈ F, t ∈ S.complete R := fun _ r => (mem_filter.mp r).2
  have cover : ∀ l, (l,t) ∈ S.targets → ∃ R ∈ F, l ∈ S.complete R := by
    intro l s
    obtain ⟨R,r,k⟩ := hit _ s
    exact ⟨R,mem_filter.mpr ⟨r,(pair_iff.mp k).2.1⟩,(pair_iff.mp k).1⟩
  have nine := le_antisymm (at_most_nine u v d.symm a g (fg.trans sub) sep onLine)
    (at_least_nine u a g (fg.trans sub) cover)
  refine ⟨F,⟨t,g,all,fg.trans sub,nine,sep,onLine,cover,?_⟩,
    afterNine_nonempty sub bound h hit fg nine⟩
  rintro Q ⟨l,m⟩ j
  obtain ⟨s,kl,km⟩ := mem_filter.mp j
  obtain ⟨R,r,k⟩ := hit _ s
  obtain ⟨e,f⟩ := Q.linked g (all _ Q.i) kl km (sub r) k
  have z := Q.double_turn (sub r) f.ge
  exact ⟨R,mem_filter.mpr ⟨r,(pair_iff.mp e).2.1⟩,k,f,z,Q.turn.double_turn (sub r) z.ge⟩

end TD.Skeleton

def PackingCases (P L : Type*) [DecidableEq P] [DecidableEq L] : Prop :=
  ∀ T : TD P L, ∀ S : T.Skeleton, S.Regular → ∀ U D,
    T.Pieces S.extra U D → T.Squares S.extra U D → ∀ o ∈ S.axisPts,
      (∀ Y ∈ D, ∀ V ∈ S.cols, S.Straight Y V o) →
      (∀ Q : S.Selection U D o, Q.Matching ∧ Q.BalancedTargets) →
      ExactCover.Divisible S.pool S.targets → ∀ F, S.Packing U D o F →
      ∃ pivot, S.afterNine F pivot = ∅

theorem parallel_of_packing (h : PackingCases P L) : ParallelCases P L := by
  apply parallel_of_cyclic
  intro T S reg U D pieces squares o a lines tests
  by_contra n
  obtain ⟨F,f,live⟩ := TD.Skeleton.packing n pieces a lines
  obtain ⟨pivot,e⟩ := h T S reg U D pieces squares o a lines tests (TD.Skeleton.divisible_of_not_rejected n) F f
  exact (live pivot).ne_empty e

end TomarPencil

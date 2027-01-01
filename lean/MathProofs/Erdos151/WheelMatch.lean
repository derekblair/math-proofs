import MathProofs.Erdos151.WheelCut
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Match every triangle off the wheel to a distinct nonspoke edge.
A spoke can occur in just one such triangle. Each spoke used by a
subfamily is charged to a different unused triangle-edge incidence. -/

noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {p : V}

def Wheel.Charge (w : Wheel F p) (U : Finset (Finset (Sym2 V))) (a : V)
    (e : Sym2 V) (t : Finset (Sym2 V)) : Prop :=
  e ∈ U.biUnion id \ w.spokeset ∧ t ∈ faces F ∧ e ∈ t ∧ t ∉ U ∧
    ∃ x, e = s(a,x) ∧ F.Adj a x ∧
      ((x = w.succ a ∧ s(p,a) ∈ t) ∨
       (s(a,w.succ a) ∉ U.biUnion id ∧ ∀ y, s(p,y) ∉ t))

theorem Wheel.charge_exists (w : Wheel F p) (core : Core G F)
    (hk : G.CliqueFree 4) (cub : Cubic F) (bd : Bounded G)
    {U : Finset (Finset (Sym2 V))} (sub : U ⊆ w.openFaces) {a : V}
    (ha : a ∈ w.rim) (hit : s(p,a) ∈ U.biUnion id) :
    ∃ e t, w.Charge U a e t := by
  have pa := w.center a ha
  obtain ⟨hb,ab,_⟩ := w.step a ha
  have pb := w.center _ hb
  by_cases use : s(a,w.succ a) ∈ U.biUnion id
  · exact ⟨_,_,mem_sdiff.mpr ⟨use,w.outer pa.ne.symm pb.ne.symm⟩,
      face_in pa pb ab,by simp [face],fun m => w.blocked ha hb ab.ne (sub m),
      _,rfl,ab,.inl ⟨rfl,by simp [face]⟩⟩
  obtain ⟨t,ht,et⟩ := mem_biUnion.mp hit
  obtain ⟨_,z,pz,az,rfl⟩ := face_at (mem_filter.mp (sub ht)).1 et
  have hz : s(a,z) ∈ U.biUnion id := mem_biUnion.mpr ⟨_,ht,by simp [face]⟩
  obtain ⟨x,y,ax,ay,xp,yp,xy,hx,hy⟩ :=
    link_cross core hk cub bd pa (fun i => s(a,i) ∈ U.biUnion id)
      ⟨z,az,pz,hz⟩ ⟨_,ab,pb,use⟩
  refine ⟨_,_,mem_sdiff.mpr ⟨hx,w.outer pa.ne.symm xp⟩,face_in ax ay xy,by simp [face],
    fun m => hy (mem_biUnion.mpr ⟨_,m,by simp [face]⟩),x,rfl,ax,.inr ⟨use,?_⟩⟩
  intro i h
  simp only [face,mem_insert,mem_singleton,Sym2.eq_iff] at h
  have := pa.ne
  grind

theorem Wheel.charge_unique (w : Wheel F p) {U : Finset (Finset (Sym2 V))}
    {a b : V} (ha : a ∈ w.rim) (hb : b ∈ w.rim) {e : Sym2 V} {t : Finset (Sym2 V)}
    (ca : w.Charge U a e t) (cb : w.Charge U b e t) : a = b := by
  obtain ⟨he,_,_,_,x,rfl,ax,dx⟩ := ca
  obtain ⟨_,_,_,_,y,eq,_,dy⟩ := cb
  rcases Sym2.eq_iff.mp eq with h | ⟨ay,xb⟩
  · exact h.1
  subst y
  subst b
  have used := (mem_sdiff.mp he).1
  have back : s(x,a) ∈ U.biUnion id := Sym2.eq_swap ▸ used
  have adj := w.induced a ha x hb ax
  rcases dx with ⟨eq,h⟩|⟨n,f⟩ <;> rcases dy with ⟨eq',k⟩|⟨n',g⟩
  · exact (w.directed a ha (by rw [← eq,← eq'])).elim
  · exact (g _ h).elim
  · exact (f _ k).elim
  · rcases adj with h|h
    · exact (n (h.symm ▸ used)).elim
    · exact (n' (h.symm ▸ back)).elim

theorem Wheel.waste (w : Wheel F p) (core : Core G F)
    (hk : G.CliqueFree 4) (cub : Cubic F) (bd : Bounded G)
    {U : Finset (Finset (Sym2 V))} (sub : U ⊆ w.openFaces) :
    (U.biUnion id ∩ w.spokeset).card ≤
      ∑ e ∈ U.biUnion id \ w.spokeset, (((faces F) \ U).filter (e ∈ ·)).card := by
  let A := w.rim.filter fun a => s(p,a) ∈ U.biUnion id
  have cover : U.biUnion id ∩ w.spokeset ⊆ A.image (fun i => s(p,i)) := by
    intro e h
    obtain ⟨hit,mem⟩ := mem_inter.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp mem
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,hit⟩)
  refine ((card_le_card cover).trans card_image_le).trans ?_
  have ch (a : A) := w.charge_exists core hk cub bd sub
    (mem_filter.mp a.property).1 (mem_filter.mp a.property).2
  choose edge tri charged using ch
  let T := (U.biUnion id \ w.spokeset).sigma
    (fun e => ((faces F) \ U).filter (e ∈ ·))
  let f : A → T := fun a => ⟨⟨edge a,tri a⟩,mem_sigma.mpr
    ⟨(charged a).1,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨(charged a).2.1,(charged a).2.2.2.1⟩,(charged a).2.2.1⟩⟩⟩
  have inj : Function.Injective f := by
    intro a b eq
    have e : edge a = edge b := congrArg (fun z : T => z.val.fst) eq
    have t : tri a = tri b := congrArg (fun z : T => z.val.snd) eq
    exact Subtype.ext (w.charge_unique (mem_filter.mp a.property).1
      (mem_filter.mp b.property).1 (charged a) (by rw [e,t]; exact charged b))
  have h := card_le_card_of_injective inj
  unfold T at h
  rwa [card_sigma] at h

theorem Wheel.hall (w : Wheel F p) (core : Core G F)
    (hk : G.CliqueFree 4) (cub : Cubic F) (bd : Bounded G)
    {U : Finset (Finset (Sym2 V))} (sub : U ⊆ w.openFaces) :
    U.card ≤ (U.biUnion id \ w.spokeset).card := by
  let E := U.biUnion id
  let n := fun e : Sym2 V => (U.filter (e ∈ ·)).card
  have count : ∑ e ∈ E, n e = U.card * 3 := by
    have rev := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := U) (t := E) (fun t e => e ∈ t)
    change (∑ t ∈ U, (E.filter (· ∈ t)).card) = ∑ e ∈ E, n e at rev
    rw [← rev]
    have each (t) (ht : t ∈ U) : (E.filter (· ∈ t)).card = 3 := by
      have eq : E.filter (· ∈ t) = t := by
        ext e
        exact mem_filter.trans ⟨And.right,fun h => ⟨mem_biUnion.mpr ⟨t,ht,h⟩,h⟩⟩
      rw [eq]
      exact face_size (mem_filter.mp (sub ht)).1
    rw [sum_congr rfl each,sum_const,smul_eq_mul]
  have spoke_count : ∑ e ∈ E ∩ w.spokeset, n e ≤ (E ∩ w.spokeset).card := by
    have each (e) (he : e ∈ E ∩ w.spokeset) : n e ≤ 1 := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_inter.mp he).2
      exact (card_le_card (filter_subset_filter _ sub)).trans (w.one_open cub ha)
    simpa using sum_le_sum each
  have mix (e : Sym2 V) (_he : e ∈ E \ w.spokeset) :
      n e + (((faces F) \ U).filter (e ∈ ·)).card ≤ 3 := by
    have inc : U ⊆ faces F := sub.trans (filter_subset _ _)
    unfold n
    have eq : ((faces F) \ U).filter (e ∈ ·) =
        (faces F).filter (e ∈ ·) \ U.filter (e ∈ ·) := by
      ext t
      simp only [mem_filter,mem_sdiff]
      tauto
    rw [eq,card_sdiff_of_subset (filter_subset_filter _ inc)]
    have m := card_le_card (filter_subset_filter (e ∈ ·) inc)
    have b := faces_bound cub e
    omega
  have all := sum_le_sum mix
  rw [sum_add_distrib,sum_const,smul_eq_mul] at all
  have lose := w.waste core hk cub bd sub
  rw [← sum_inter_add_sum_sdiff E w.spokeset n] at count
  change U.card ≤ (E \ w.spokeset).card
  change (E ∩ w.spokeset).card ≤ ∑ e ∈ E \ w.spokeset, (((faces F) \ U).filter (e ∈ ·)).card at lose
  omega

theorem Wheel.matching (w : Wheel F p) (core : Core G F)
    (hk : G.CliqueFree 4) (cub : Cubic F) (bd : Bounded G) :
    ∃ f : w.openFaces → Sym2 V, Function.Injective f ∧
      ∀ t, f t ∈ t.val \ w.spokeset := by
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun t : w.openFaces =>
    t.val \ w.spokeset)).mp
  intro S
  let U := S.image Subtype.val
  have sub : U ⊆ w.openFaces := by
    intro t h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact u.property
  have h := w.hall core hk cub bd sub
  have sz : U.card = S.card := card_image_of_injective _ Subtype.val_injective
  rw [← sz]
  refine h.trans (card_le_card ?_)
  intro e m
  obtain ⟨me,ne⟩ := mem_sdiff.mp m
  obtain ⟨t,ht,et⟩ := mem_biUnion.mp me
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  exact mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨et,ne⟩⟩

end Erdos151

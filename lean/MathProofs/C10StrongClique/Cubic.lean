import MathProofs.C10StrongClique.Lower

/-! A local bound for subcubic strong cliques, independent of girth.
In an eleven-edge counterexample every selected edge would have four
different neighbors. Use a selected edge at a vertex of degree at most
two in the selected graph, and count the edges leaving these four rows.
-/

namespace C10Profile.Cubic
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

structure Bad (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop where
  sub : H ≤ G
  strong : StrongEdges G H
  cap : ∀ v, G.degree v ≤ 3
  size : H.edgeFinset.card = 11

def side (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  (G.neighborFinset x).erase y

variable (B : Bad G H) {x y : V}
include B

theorem sides (e : H.Adj x y) :
    (side G x y).card = 2 ∧ (side G y x).card = 2 ∧ Disjoint (side G x y) (side G y x) := by
  let S := side G x y ∪ side G y x
  let U := S.biUnion fun v => G.incidenceFinset v
  have inc (u v : V) (uv : H.Adj u v) (h : u ∈ S ∨ v ∈ S) : s(u,v) ∈ U := by
    rcases h with h|h
    · exact mem_biUnion.mpr ⟨u,h,mem_incidenceFinset.mpr
        (G.mk'_mem_incidenceSet_left_iff.mpr (B.sub uv))⟩
    · exact mem_biUnion.mpr ⟨v,h,mem_incidenceFinset.mpr
        (G.mk'_mem_incidenceSet_right_iff.mpr (B.sub uv))⟩
  have incl : H.edgeFinset ⊆ insert s(x,y) U := by
    intro f
    induction f using Sym2.inductionOn with
    | _ u v =>
      intro hf
      have h := H.mem_edgeSet.mp (mem_edgeFinset.mp hf)
      rw [mem_insert,Sym2.eq_iff]
      apply Or.imp_right (inc u v h)
      have st := B.strong e h
      have a := B.sub h
      have b := a.symm
      simp only [S,side,mem_union,mem_erase,mem_neighborFinset]
      grind
  have n := (card_le_card incl).trans (card_insert_le _ _)
  have b : U.card ≤ S.card*3 := card_biUnion_le_card_mul _ _ _ fun v _ =>
    (G.card_incidenceFinset_eq_degree v).trans_le (B.cap v)
  have sm (u v) (a : G.Adj u v) : (side G u v).card ≤ 2 := by
    rw [side,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr a),card_neighborFinset_eq_degree]
    have := B.cap u
    omega
  have sa := sm x y (B.sub e)
  have sb := sm y x (B.sub e).symm
  have hu : S.card + (side G x y ∩ side G y x).card = _ := card_union_add_card_inter _ _
  rw [B.size] at n
  refine ⟨by omega,by omega,?_⟩
  rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
  omega

theorem triangle (e : H.Adj x y) {z} (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  exact disjoint_left.mp (sides B e).2.2
    (mem_erase.mpr ⟨yz.ne.symm,(G.mem_neighborFinset _ _).mpr xz⟩)
    (mem_erase.mpr ⟨xz.ne.symm,(G.mem_neighborFinset _ _).mpr yz⟩)

omit [DecidableEq V] in
theorem low : ∃ x y, H.Adj x y ∧ H.degree x ≤ 2 := by
  by_contra! h
  have dvd : 3 ∣ ∑ v, H.degree v := by
    apply Finset.dvd_sum
    intro v _
    by_cases hv : H.degree v = 0
    · simp [hv]
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (H.neighborFinset v).card by
      rw [card_neighborFinset_eq_degree]; omega)
    have a := h v w ((H.mem_neighborFinset _ _).mp hw)
    have b := (H.degree_le_of_le B.sub).trans (B.cap v)
    rw [show H.degree v = 3 by omega]
  rw [sum_degrees_eq_twice_card_edges,B.size] at dvd
  omega

omit B in
def far (G : SimpleGraph V) (x y v : V) : Prop := ¬ G.Adj x v ∧ ¬ G.Adj y v
instance (G : SimpleGraph V) [DecidableRel G.Adj] (x y v) : Decidable (far G x y v) :=
  by unfold far; infer_instance

def row (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (x y p : V) :=
  (H.neighborFinset p).filter (far G x y)

theorem row_le {a} (xa : G.Adj x a) (xy : H.Adj x y) : (row G H x y a).card ≤ 2 := by
  have incl : row G H x y a ⊆ (G.neighborFinset a).erase x := by
    intro v hv
    obtain ⟨h,o⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨fun e => o.2 (e.symm ▸ (B.sub xy).symm),
      (G.mem_neighborFinset _ _).mpr (B.sub ((H.mem_neighborFinset _ _).mp h))⟩
  apply (card_le_card incl).trans
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr xa.symm),card_neighborFinset_eq_degree]
  have := B.cap a
  omega

omit B in
omit [DecidableEq V] in
theorem row_flip (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (x y v) :
    row G H y x v = row G H x y v := by
  ext z; simp only [row,mem_filter,far,and_comm]

/-- Four edges at most can be charged to the y-side rows after
the edges at x and y have already been counted. -/
theorem row_sum {a b} (xy : H.Adj x y) (_ab : a ≠ b) (ha : side G x y = {a,b})
    (hxy : H.degree x + H.degree y ≤ 5) :
    3 ≤ (row G H x y a).card + (row G H x y b).card ∧
    (H.degree x + H.degree y ≤ 4 → 2 ≤ H.degree x →
      4 ≤ (row G H x y a).card + (row G H x y b).card) ∧
    3 ≤ H.degree x + H.degree y ∧ (2 ≤ H.degree x → 4 ≤ H.degree x + H.degree y) := by
  let X := H.incidenceFinset x ∪ H.incidenceFinset y
  let D (p : V) := (G.incidenceFinset p).erase s(y,p)
  let Y := (side G y x).biUnion D
  let R (p : V) := (row G H x y p).image fun z => s(p,z)
  let J : Finset (Sym2 V) := if 2 ≤ H.degree x then ∅ else {s(a,b)}
  have xa : G.Adj x a := (G.mem_neighborFinset _ _).mp (mem_erase.mp
    (show a ∈ side G x y by simp [ha])).2
  have xb : G.Adj x b := (G.mem_neighborFinset _ _).mp (mem_erase.mp
    (show b ∈ side G x y by simp [ha])).2
  have extra (e : H.Adj a b) : s(a,b) ∈ J := by
    dsimp only [J]
    split
    · rename_i hi
      have sz : 0 < ((H.neighborFinset x).erase y).card := by
        rw [card_erase_of_mem ((H.mem_neighborFinset _ _).mpr xy),card_neighborFinset_eq_degree]
        omega
      obtain ⟨v,hv⟩ := card_pos.mp sz
      obtain ⟨vy,h⟩ := mem_erase.mp hv
      have xv := (H.mem_neighborFinset _ _).mp h
      have hv : v ∈ side G x y := mem_erase.mpr ⟨vy,(G.mem_neighborFinset _ _).mpr (B.sub xv)⟩
      rw [ha,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact (triangle B xv xb (B.sub e)).elim
      · exact (triangle B xv xa (B.sub e).symm).elim
    · exact mem_singleton_self _
  have pay (u v) (h : H.Adj u v) (_nx : u ≠ x) (ny : u ≠ y) (_vx : v ≠ x) (vy : v ≠ y)
      (_yu : ¬ G.Adj y u) (yv : ¬ G.Adj y v) (xu : G.Adj x u) :
      s(u,v) ∈ (R a ∪ R b) ∪ J := by
    have hu : u ∈ side G x y := mem_erase.mpr ⟨ny,(G.mem_neighborFinset _ _).mpr xu⟩
    rw [ha,mem_insert,mem_singleton] at hu
    by_cases xv : G.Adj x v
    · have hv : v ∈ side G x y := mem_erase.mpr ⟨vy,(G.mem_neighborFinset _ _).mpr xv⟩
      rw [ha,mem_insert,mem_singleton] at hv
      apply mem_union_right
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact (h.ne rfl).elim
      · exact extra h
      · rw [Sym2.eq_swap]; exact extra h.symm
      · exact (h.ne rfl).elim
    · have hr : s(u,v) ∈ R u := mem_image.mpr ⟨v,mem_filter.mpr
        ⟨(H.mem_neighborFinset _ _).mpr h,⟨xv,yv⟩⟩,rfl⟩
      apply mem_union_left
      rcases hu with rfl|rfl
      · exact mem_union_left _ hr
      · exact mem_union_right _ hr
  have paidY (u v) (h : H.Adj u v) (ux : u ≠ x) (vy : v ≠ y) (yu : G.Adj y u) :
      s(u,v) ∈ Y := by
    apply mem_biUnion.mpr
    refine ⟨u,mem_erase.mpr ⟨ux,(G.mem_neighborFinset _ _).mpr yu⟩,
      mem_erase.mpr ⟨?_,mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_left_iff.mpr (B.sub h))⟩⟩
    rw [Ne,Sym2.eq_iff]; grind
  have incl : H.edgeFinset ⊆ (X ∪ Y) ∪ ((R a ∪ R b) ∪ J) := by
    intro f
    induction f using Sym2.inductionOn with
    | _ u v =>
      intro hf
      have h := H.mem_edgeSet.mp (mem_edgeFinset.mp hf)
      have edgeU := mem_incidenceFinset.mpr (H.mk'_mem_incidenceSet_left_iff.mpr h)
      have edgeV := mem_incidenceFinset.mpr (H.mk'_mem_incidenceSet_right_iff.mpr h)
      by_cases ux : u = x
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (ux ▸ edgeU)))
      by_cases uy : u = y
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (uy ▸ edgeU)))
      by_cases vx : v = x
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (vx ▸ edgeV)))
      by_cases vy : v = y
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (vy ▸ edgeV)))
      by_cases yu : G.Adj y u
      · exact mem_union_left _ (mem_union_right _ (paidY _ _ h ux vy yu))
      by_cases yv : G.Adj y v
      · rw [Sym2.eq_swap]; exact mem_union_left _ (mem_union_right _ (paidY _ _ h.symm vx uy yv))
      apply mem_union_right
      rcases B.strong xy h with a|a|a|a|a|a|a|a
      · exact (ux a.symm).elim
      · exact (vx a.symm).elim
      · exact (uy a.symm).elim
      · exact (vy a.symm).elim
      · exact pay _ _ h ux uy vx vy yu yv a
      · rw [Sym2.eq_swap]; exact pay _ _ h.symm vx vy ux uy yv yu a
      · contradiction
      · contradiction
  have xc : X.card + 1 ≤ H.degree x + H.degree y := by
    have tt := card_union_add_card_inter (H.incidenceFinset x) (H.incidenceFinset y)
    rw [card_incidenceFinset_eq_degree,card_incidenceFinset_eq_degree] at tt
    have zz : 0 < (H.incidenceFinset x ∩ H.incidenceFinset y).card :=
      card_pos.mpr ⟨s(x,y),mem_inter.mpr ⟨mem_incidenceFinset.mpr
        (H.mk'_mem_incidenceSet_left_iff.mpr xy),mem_incidenceFinset.mpr
        (H.mk'_mem_incidenceSet_right_iff.mpr xy)⟩⟩
    unfold X; omega
  have yc : Y.card ≤ 4 := by
    apply (card_biUnion_le_card_mul _ _ 2 ?_).trans
    · rw [(sides B xy).2.1]
    intro t ht
    have yt := (G.mem_neighborFinset _ _).mp (mem_erase.mp ht).2
    have he := mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_right_iff.mpr yt)
    dsimp only [D]
    rw [card_erase_of_mem he,card_incidenceFinset_eq_degree]
    have := B.cap t
    omega
  have z := (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le X Y) ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add
        (show (R a).card ≤ (row G H x y a).card from card_image_le)
        (show (R b).card ≤ (row G H x y b).card from card_image_le))) J.card))))
  rw [B.size] at z
  have l := row_le B xa xy
  have r := row_le B xb xy
  unfold J at z
  split at z
  · rw [card_empty] at z; omega
  · rw [card_singleton] at z
    have := (H.degree_le_of_le B.sub).trans (B.cap y)
    omega

theorem saturated {a b c t : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ta : G.Adj t a) (tb : G.Adj t b) (tc : G.Adj t c) {v} (tv : G.Adj t v) :
    v = a ∨ v = b ∨ v = c := by
  have h : ({a,b,c} : Finset V) ⊆ G.neighborFinset t := by
    simp [insert_subset_iff,ta,tb,tc]
  have e := eq_of_subset_of_card_le h ((B.cap t).trans (by simp [ab,ac,bc]))
  have m := (G.mem_neighborFinset _ _).mpr tv
  rw [← e] at m
  simpa using m

omit B in
omit [DecidableEq V] in
theorem member {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {a p}
    (h : p ∈ row G H x y a) : H.Adj a p ∧ ¬ G.Adj x p ∧ ¬ G.Adj y p :=
  ⟨(H.mem_neighborFinset _ _).mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

/-- If three rows see the same two outside vertices, all neighbors of
each of those outside vertices are accounted for. The fourth row
cannot have an exterior edge strong to the first one. -/
theorem triple {a b c d p q w : V} (e : H.Adj x y) (xa : G.Adj x a)
    (bp : b ≠ x) (ib : G.Adj x b ∨ G.Adj y b)
    (ic : G.Adj x c ∨ G.Adj y c) (id : G.Adj x d ∨ G.Adj y d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (pq : p ≠ q) (ap : p ∈ row G H x y a) (aq : q ∈ row G H x y a)
    (cp : G.Adj c p) (cq : G.Adj c q) (dp : G.Adj d p) (dq : G.Adj d q)
    (bw : w ∈ row G H x y b) : False := by
  obtain ⟨hp,px,py⟩ := member ap
  obtain ⟨hq,qx,qy⟩ := member aq
  obtain ⟨hw,wx,wy⟩ := member bw
  have xy := B.sub e
  have yx := xy.symm
  have nearA {v} := saturated B (v := v) (a := x) (b := p) (c := q) (t := a)
    (fun h => py (h ▸ yx)) (fun h => qy (h ▸ yx)) pq xa.symm (B.sub hp) (B.sub hq)
  have nearP (v : V) := saturated B (v := v) ac ad cd
    (B.sub hp).symm cp.symm dp.symm
  have nearQ (v : V) := saturated B (v := v) ac ad cd
    (B.sub hq).symm cq.symm dq.symm
  have nbp : ¬ G.Adj p b := fun h => by have := nearP b h; grind
  have nbq : ¬ G.Adj q b := fun h => by have := nearQ b h; grind
  have wp : w ≠ p := fun h => nbp (h ▸ (B.sub hw).symm)
  have wq : w ≠ q := fun h => nbq (h ▸ (B.sub hw).symm)
  have nwa : ¬ G.Adj a w := fun h => by have := nearA h; grind
  have nba : ¬ G.Adj a b := fun h => by have := nearA h; grind
  have nwp : ¬ G.Adj p w := fun h => by have := nearP w h; grind
  have st := B.strong hp hw
  grind

theorem transfer {a c p q : V} (e : H.Adj x y) (xa : G.Adj x a) (ca : c ≠ a) (cx : c ≠ x) (ay : a ≠ y)
    (yc : H.Adj y c) (pq : p ≠ q) (ap : p ∈ row G H x y a) (aq : q ∈ row G H x y a) :
    G.Adj c p := by
  obtain ⟨hp,px,py⟩ := member ap
  obtain ⟨hq,qx,qy⟩ := member aq
  have yx := (B.sub e).symm
  have xy := B.sub e
  have tc := B.sub yc
  have ac : ¬ G.Adj a c := by
    intro h
    have h' := saturated B (a := x) (b := p) (c := q) (fun eq => py (eq ▸ yx)) (fun eq => qy (eq ▸ yx)) pq
      xa.symm (B.sub hp) (B.sub hq) h
    grind
  have nca : ¬ G.Adj c a := fun h => ac h.symm
  have nya : ¬ G.Adj y a := fun ya => triangle B e xa ya
  have st := B.strong yc hp
  have ne := xa.ne
  grind

theorem impossible : False := by
  obtain ⟨x,y,xy,lowx⟩ := low B
  have hy := (H.degree_le_of_le B.sub).trans (B.cap y)
  have cap : H.degree x + H.degree y ≤ 5 := by omega
  obtain ⟨sx,sy,disj⟩ := sides B xy
  obtain ⟨a,b,ab,s⟩ : ∃ a b, a ≠ b ∧ side G x y = {a,b} ∧
      2 ≤ (row G H x y a).card := by
    obtain ⟨a,b,ab,s⟩ := card_eq_two.mp sx
    have h := (row_sum B xy ab s cap).1
    by_cases big : 2 ≤ (row G H x y a).card
    · exact ⟨a,b,ab,s,big⟩
    · exact ⟨b,a,ab.symm,s.trans (pair_comm _ _),by omega⟩
  obtain ⟨sa,big⟩ := s
  have hrow := row_sum B xy ab sa cap
  have y2 : 2 ≤ H.degree y := by omega
  have m : side H y x ⊆ side G y x := by
    intro v hv
    obtain ⟨e,h⟩ := mem_erase.mp hv
    exact mem_erase.mpr ⟨e,(G.mem_neighborFinset _ _).mpr (B.sub ((H.mem_neighborFinset _ _).mp h))⟩
  have hc : (side H y x).card = H.degree y - 1 := by
    rw [side,card_erase_of_mem ((H.mem_neighborFinset _ _).mpr xy.symm),card_neighborFinset_eq_degree]
  obtain ⟨c,cs⟩ := card_pos.mp (show 0 < (side H y x).card by omega)
  have yc := (H.mem_neighborFinset _ _).mp (mem_erase.mp cs).2
  obtain ⟨d,cd,sd⟩ : ∃ d, c ≠ d ∧ side G y x = {c,d} := by
    obtain ⟨r,t,rt,h⟩ := card_eq_two.mp sy
    have cc := m cs
    rw [h,mem_insert,mem_singleton] at cc
    rcases cc with rfl|rfl
    · exact ⟨_,rt,h⟩
    · exact ⟨_,rt.symm,h.trans (pair_comm _ _)⟩
  have ma : a ∈ side G x y := by simp [sa]
  have mb : b ∈ side G x y := by simp [sa]
  have mc := m cs
  have md : d ∈ side G y x := by simp [sd]
  have xa := (G.mem_neighborFinset _ _).mp (mem_erase.mp ma).2
  have xb := (G.mem_neighborFinset _ _).mp (mem_erase.mp mb).2
  have yd := (G.mem_neighborFinset _ _).mp (mem_erase.mp md).2
  have ac : a ≠ c := fun e => disjoint_left.mp disj ma (e.symm ▸ mc)
  have ad : a ≠ d := fun e => disjoint_left.mp disj ma (e.symm ▸ md)
  have bc : b ≠ c := fun e => disjoint_left.mp disj mb (e.symm ▸ mc)
  have bd : b ≠ d := fun e => disjoint_left.mp disj mb (e.symm ▸ md)
  have ar := row_le B xa xy
  have br := row_le B xb xy
  obtain ⟨p,q,pq,ra⟩ := card_eq_two.mp (show (row G H x y a).card = 2 by omega)
  have ap : p ∈ row G H x y a := by simp [ra]
  have aq : q ∈ row G H x y a := by simp [ra]
  have cp := transfer B xy xa ac.symm (mem_erase.mp mc).1 (mem_erase.mp ma).1 yc pq ap aq
  have cq := transfer B xy xa ac.symm (mem_erase.mp mc).1 (mem_erase.mp ma).1 yc pq.symm aq ap
  by_cases hd : H.Adj y d
  · have dp := transfer B xy xa ad.symm (mem_erase.mp md).1 (mem_erase.mp ma).1 hd pq ap aq
    have dq := transfer B xy xa ad.symm (mem_erase.mp md).1 (mem_erase.mp ma).1 hd pq.symm aq ap
    obtain ⟨w,bw⟩ := card_pos.mp (show 0 < (row G H x y b).card by omega)
    exact triple B xy xa xb.ne.symm (.inl xb) (.inr (B.sub yc)) (.inr yd)
      ab ac ad bc bd cd pq ap aq cp cq dp dq bw
  have ys : H.degree y ≤ 2 := by
    by_contra! hi
    have same := eq_of_subset_of_card_le m (by omega)
    exact hd ((H.mem_neighborFinset _ _).mp (mem_erase.mp (same.symm ▸ md :
      d ∈ side H y x)).2)
  have nx : 2 ≤ H.degree x := by
    obtain ⟨_,_,_,h⟩ := row_sum B xy.symm cd sd (by omega)
    have := h y2
    omega
  have sum := hrow.2.1 (by omega) nx
  obtain ⟨r,t,rt,rb⟩ := card_eq_two.mp (show (row G H x y b).card = 2 by omega)
  have b1 : r ∈ row G H x y b := by simp [rb]
  have b2 : t ∈ row G H x y b := by simp [rb]
  have cr := transfer B xy xb bc.symm (mem_erase.mp mc).1 (mem_erase.mp mb).1 yc rt b1 b2
  have ct := transfer B xy xb bc.symm (mem_erase.mp mc).1 (mem_erase.mp mb).1 yc rt.symm b2 b1
  have sat {v} := saturated B (v := v) (a := y) (b := r) (c := t) (fun eq => (member b1).2.1 (eq ▸ B.sub xy))
    (fun eq => (member b2).2.1 (eq ▸ B.sub xy)) rt (B.sub yc).symm cr ct
  have back (v) (cv : G.Adj c v) (av : v ∈ row G H x y a) : G.Adj b v := by
    rcases sat cv with e|e|e
    · exact ((member av).2.1 (e.symm ▸ B.sub xy)).elim
    · rw [e]; exact B.sub (member b1).1
    · rw [e]; exact B.sub (member b2).1
  have sumY := (row_sum B xy.symm cd sd (by omega)).1
  have cr' := row_le B (B.sub yc) xy.symm
  have pos : 0 < (row G H y x d).card := by omega
  rw [row_flip] at pos
  obtain ⟨w,dw⟩ := card_pos.mp pos
  exact triple B xy xa (mem_erase.mp md).1 (.inr yd) (.inr (B.sub yc)) (.inl xb)
    ad ac ab cd.symm bd.symm bc.symm pq ap aq cp cq (back p cp ap) (back q cq aq) dw

omit B [DecidableEq V] in
theorem restrict (H : SimpleGraph V) [DecidableRel H.Adj] {n : ℕ} (h : n ≤ H.edgeFinset.card) :
    ∃ (K : SimpleGraph V) (_ : DecidableRel K.Adj), K ≤ H ∧ K.edgeFinset.card = n := by
  classical
  obtain ⟨A,sa,ca⟩ := exists_subset_card_eq h
  have make (K : SimpleGraph V) [DecidableRel K.Adj] (e : K.edgeSet = (A : Set (Sym2 V))) :
      K ≤ H ∧ K.edgeFinset.card = n := by
    have eq : K.edgeFinset = A := by ext; rw [mem_edgeFinset,e]; rfl
    exact ⟨fun _ _ j => H.mem_edgeSet.mp (mem_edgeFinset.mp
      (sa (eq ▸ (mem_edgeFinset.mpr (K.mem_edgeSet.mpr j))))),by rw [eq,ca]⟩
  let K := fromEdgeSet (A : Set (Sym2 V))
  refine ⟨K,inferInstance,make K ?_⟩
  rw [show K = fromEdgeSet (A : Set (Sym2 V)) from rfl,edgeSet_fromEdgeSet]
  exact Set.ext fun _ => ⟨fun a => a.1,
    fun a => ⟨a,H.edgeSet_subset_compl_diagSet (mem_edgeFinset.mp (sa a))⟩⟩

omit B [DecidableEq V] in
theorem upper (sub : H ≤ G) (strong : StrongEdges G H) (cap : ∀ v, G.degree v ≤ 3) :
    H.edgeFinset.card ≤ 10 := by
  classical
  by_contra! h
  obtain ⟨K,_,s,sz⟩ := restrict H (show 11 ≤ H.edgeFinset.card by omega)
  exact impossible (G := G) (H := K) ⟨s.trans sub,fun _ _ _ _ a b => strong (s a) (s b),cap,sz⟩

end C10Profile.Cubic

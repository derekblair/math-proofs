import MathProofs.C10StrongClique.Six.Bridge

/-! Common exterior neighbors and two three-edge paths. -/

namespace C10Profile.Six
open Finset SimpleGraph Common

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {Δ : ℕ} {R : Finset V} {x y z w : V}

def shared (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (x y : V) :=
  ext G R x ∩ ext G R y

theorem flip (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (x y : V) :
    shared G R x y = shared G R y x := inter_comm _ _

theorem room (e : Example G H Δ) (R : Finset V) (x : V) :
    (ext G R x).card ≤ Δ :=
  (card_le_card sdiff_subset).trans ((G.card_neighborFinset_eq_degree _).le.trans (e.cap _))

theorem side_size (e : Example G H Δ) (R : Finset V) (x y : V) :
    (ext H R x).card ≤ (sideSet G H R x y).card + (shared G R x y).card :=
  (card_sdiff_add_card_inter (ext H R x) (ext G R y)).symm.le.trans
    (Nat.add_le_add le_rfl (card_le_card (inter_subset_inter (ext_sub e _ _) Subset.rfl)))

theorem full (e : Example G H Δ) (size : Δ ≤ (ext H R x).card) : ext G R x = ext H R x :=
  (eq_of_subset_of_card_le (ext_sub e _ _) ((room e _ _).trans size)).symm

theorem gap (e : Example G H Δ) (size : Δ ≤ (ext H R x).card) (m : y ∈ R) : ¬ G.Adj x y := by
  intro h
  have t : insert y (ext H R x) ⊆ G.neighborFinset x := insert_subset_iff.mpr
    ⟨(G.mem_neighborFinset _ _).mpr h,(ext_sub e _ _).trans sdiff_subset⟩
  have a := (card_le_card t).trans ((G.card_neighborFinset_eq_degree _).le.trans (e.cap _))
  rw [card_insert_of_notMem (show y ∉ ext H R x from fun g => (mem_sdiff.mp g).2 m)] at a
  omega

theorem fence (e : Example G H 6) (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (sx : 6 ≤ (ext H R x).card) (sy : 5 ≤ (ext H R y).card)
    (manyY : 2 ≤ (shared G R y z).card) (b : (shared G R x y).card + 3 ≤ (ext H R y).card)
    (small : (shared G R x y).card ≤ 3) : shared G R x z ⊆ shared G R x y := by
  have miss := gap e sx hy
  have u : 2 ≤ (shared G R x y).card := many (r := 2) e.sub e.strong e.free xy miss (by omega) sy
  have h := side_size e R x y
  have l := side_size e R y x
  rw [flip G R y x] at l
  have s : ∃ v ∈ ext H R y, G.Adj z v := by
    by_contra! none
    have inc : shared G R y z ⊆ ext G R y \ ext H R y := by
      intro v hv
      obtain ⟨a,d⟩ := mem_inter.mp hv
      exact mem_sdiff.mpr ⟨a,fun t => none v t (member G d).1⟩
    have t := card_le_card inc
    rw [card_sdiff_of_subset (ext_sub e R y)] at t
    have := room e R y
    omega
  obtain ⟨v,hv,d⟩ := s
  intro a ha
  obtain ⟨ax,az⟩ := mem_inter.mp ha
  refine mem_inter.mpr ⟨ax,?_⟩
  by_contra bad
  rw [full e sx] at ax
  exact block e hx hy hz xy zx zy miss (by omega) (by omega) (card_pos.mp (by
    change 0 < (shared G R x y).card; omega))
    (show a ∈ sideSet G H R x y from mem_sdiff.mpr ⟨ax,bad⟩) (member G az).1 hv d

theorem three (e : Example G H 6) (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y)
    (sx : 6 ≤ (ext H R x).card) (sy : 5 ≤ (ext H R y).card)
    (sz : 6 ≤ (ext H R z).card) : 3 ≤ (shared G R x y).card := by
  by_contra! small
  have b : 2 ≤ (shared G R y z).card := by
    rw [flip]
    exact many (r := 2) e.sub e.strong e.free zy (gap e sz hy) (by omega) sy
  have c : 3 ≤ (shared G R x z).card := many e.sub e.strong e.free zx.symm (gap e sx hz) sx sz
  have := card_le_card (fence e hx hy hz xy zx zy sx sy b (by omega) (by omega))
  omega

set_option maxHeartbeats 1000000 in
theorem paths (e : Example G H Δ) (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hw : w ∈ R)
    (xy : x ≠ y) (zy : z ≠ y) (xz : x ≠ z) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z)
    (miss : ¬ G.Adj x y) (missing : ¬ G.Adj z y) (U : Finset V)
    (inY : U ⊆ ext G R y)
    (left : shared G R x y ⊆ U) (right : shared G R z y ⊆ U)
    (s : U.card + 2 ≤ (ext H R x).card) (t : U.card + 2 ≤ (ext H R y).card)
    (l : U.card < (ext H R z).card)
    (back : 2 ≤ (shared G R x w ∩ U).card) (last : 1 ≤ (shared G R z w ∩ U).card) : False := by
  have h := side_size e R x y
  have k := side_size e R z y
  have u := card_le_card left
  have v := card_le_card right
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (sideSet G H R z y).card by omega)
  obtain ⟨a,ha,ad⟩ := other (show 2 ≤ (sideSet G H R x y).card by omega) d
  have middle : 2 ≤ (ext H R y \ U).card := by have := le_card_sdiff U (ext H R y); omega
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (ext H R y \ U).card by omega)
  obtain ⟨c,hc,cb⟩ := other middle b
  obtain ⟨f,hf⟩ := card_pos.mp last
  obtain ⟨g,hg,gf⟩ := other back f
  obtain ⟨mb,bu⟩ := mem_sdiff.mp hb
  obtain ⟨mc,cu⟩ := mem_sdiff.mp hc
  have b' : b ∈ sideSet G H R y x := mem_sdiff.mpr ⟨mb,fun p =>
    bu (left (mem_inter.mpr ⟨p,ext_sub e _ _ mb⟩))⟩
  have c' : c ∈ sideSet G H R y z := mem_sdiff.mpr ⟨mc,fun p =>
    cu (right (mem_inter.mpr ⟨p,ext_sub e _ _ mc⟩))⟩
  obtain ⟨xa,ya,ma⟩ := side_mem e ha
  obtain ⟨zd,yd,md⟩ := side_mem e hd
  obtain ⟨yb,_,ob⟩ := side_mem e b'
  obtain ⟨yc,_,oc⟩ := side_mem e c'
  obtain ⟨fw,fu⟩ := mem_inter.mp hf
  obtain ⟨gw,gu⟩ := mem_inter.mp hg
  obtain ⟨zf,mf⟩ := member G (mem_inter.mp fw).1
  obtain ⟨xg,mg⟩ := member G (mem_inter.mp gw).1
  have wf := (member G (mem_inter.mp fw).2).1
  have wg := (member G (mem_inter.mp gw).2).1
  have yf := (member G (inY fu)).1
  have yg := (member G (inY gu)).1
  apply cycle e.free x a b y c d z f w g xa (bridge e hx hy xy miss ha b') yb.symm yc
    (bridge e hz hy zy missing hd c').symm zd.symm zf wf.symm wg xg.symm
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  grind (splits := 80)

end C10Profile.Six

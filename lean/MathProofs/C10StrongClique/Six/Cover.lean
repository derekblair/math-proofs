import MathProofs.C10StrongClique.Six.Hall

/-! Three full exterior neighborhoods and two of size at least five
suffice for a ten-cycle. -/

namespace C10Profile.Six
open Finset SimpleGraph Common

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    {R : Finset V} {x y z w t : V}

theorem arrange {Δ : ℕ} (e : Example G H Δ) (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (hw : w ∈ R) (ht : t ∈ R)
    (xy : x ≠ y) (zy : z ≠ y) (xz : x ≠ z) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z)
    (tx : t ≠ x) (ty : t ≠ y) (tz : t ≠ z) (wt : w ≠ t)
    (lo : 6 ≤ Δ) (sx : Δ ≤ (ext H R x).card) (sy : Δ ≤ (ext H R y).card)
    (sz : Δ ≤ (ext H R z).card) (sw : 5 ≤ (ext H R w).card) (st : 5 ≤ (ext H R t).card)
    (a : 4 ≤ (shared G R x y).card) (b : 3 ≤ (shared G R y w).card)
    (c : 3 ≤ (shared G R z w).card) (d : 3 ≤ (shared G R z t).card)
    (f : 3 ≤ (shared G R x t).card) : False := by
  rw [flip G R z w] at c
  rw [flip G R x t] at f
  let P : Fin 5 ↪ V := ⟨![x,y,w,z,t],by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind⟩
  let F (i : Fin 5) := shared G R (P i) (P (i+1))
  have bad (q : Fin 5 ↪ V) (m : ∀ i, q i ∈ ![shared G R x y, shared G R y w,
      shared G R w z, shared G R z t, shared G R t x] i) : False := by
    have h (i) : q i ∈ F i := by fin_cases i <;> exact m _
    have l (i) : P i ∈ R := by fin_cases i <;> first | exact hx | exact hy | exact hw | exact hz | exact ht
    apply alternating e.free P q
    · exact fun i j eq => (member G (mem_inter.mp (h j)).1).2 (eq ▸ l i)
    exact fun i => ⟨(member G (mem_inter.mp (h i)).1).1,(member G (mem_inter.mp (h i)).2).1⟩
  rcases fault _ _ _ _ _ a b c d f bad with ⟨size,u,_,_,j⟩|⟨U,size,hb,hc,hd,hf⟩
  · let U := shared G R x y
    have n : (shared G R y w ∩ shared G R t x).card ≥ 2 := by
      have l := card_le_card (union_subset u j)
      have k := card_union_add_card_inter (shared G R y w) (shared G R t x)
      omega
    have hit : 2 ≤ (shared G R x t ∩ U).card := by
      rw [flip,inter_eq_left.mpr j]; omega
    have last : 1 ≤ (shared G R w t ∩ U).card := by
      apply le_trans (by decide : 1 ≤ 2)
      apply le_trans n
      apply card_le_card
      intro i hi
      obtain ⟨p,r⟩ := mem_inter.mp hi
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp p).2,(mem_inter.mp r).1⟩,u p⟩
    change U.card = 4 at size
    have rev : shared G R w y ⊆ U := by rw [flip]; exact u
    exact paths e hx hy hw ht xy wy wx.symm tx ty wt.symm (gap e sx hy)
      (fun h => gap e sy hw h.symm) U inter_subset_right Subset.rfl rev
      (by omega) (by omega) (by omega) hit last
  · have p : U ⊆ ext G R x := hf ▸ (show shared G R t x ⊆ ext G R x from inter_subset_right)
    have q : U ⊆ ext G R w := hc ▸ (show shared G R w z ⊆ ext G R w from inter_subset_left)
    have r : U ⊆ ext G R t := hd ▸ (show shared G R z t ⊆ ext G R t from inter_subset_right)
    have s : U ⊆ ext G R z := hc ▸ (show shared G R w z ⊆ ext G R z from inter_subset_right)
    have rev : shared G R t z ⊆ U := by rw [flip,hd]
    apply paths e hw hz ht hx wz tz wt wx.symm xz tx.symm (fun h => gap e sz hw h.symm)
      (fun h => gap e sz ht h.symm) U s hc.le rev (by omega) (by omega) (by omega)
    · rw [inter_eq_right.mpr (show U ⊆ shared G R w x from subset_inter q p)]; omega
    · rw [hf,inter_self]; omega

private theorem arrangeSix (e : Example G H 6) (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (hw : w ∈ R) (ht : t ∈ R)
    (xy : x ≠ y) (zy : z ≠ y) (xz : x ≠ z) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z)
    (tx : t ≠ x) (ty : t ≠ y) (tz : t ≠ z) (wt : w ≠ t)
    (sx : 6 ≤ (ext H R x).card) (sy : 6 ≤ (ext H R y).card)
    (sz : 6 ≤ (ext H R z).card) (sw : 5 ≤ (ext H R w).card) (st : 5 ≤ (ext H R t).card) :
    False := by
  have a := four_common e hx hy hz hw xy zy xz wx wy wz sx sy sz sw
  have b := three e hy hw hx wy.symm xy wx.symm sy sw sx
  have c := three e hz hw hx wz.symm xz wx.symm sz sw sx
  have d := three e hz ht hx tz.symm xz tx.symm sz st sx
  have f := three e hx ht hy tx.symm xy.symm ty.symm sx st sy
  exact arrange e hx hy hz hw ht xy zy xz wx wy wz tx ty tz wt le_rfl sx sy sz sw st a b c d f

theorem no_cover (e : Example G H 6) (cover : Cover H 5) : False := by
  obtain ⟨R,n,h⟩ := cover
  let K := G.induce (R : Set V)
  obtain ⟨D,b,eq⟩ := allocation (a := 1) R h e.sub e.cap (by rw [e.count,n])
  let cost (v : R) := K.degree v + D v
  have total : ∑ v, cost v ≤ 2 := by
    unfold cost
    rw [sum_add_distrib,sum_degrees_eq_twice_card_edges]
    change K.edgeFinset.card + ∑ v, D v ≤ 1 at b
    omega
  have one (v : R) : 5 ≤ (ext H R v).card := by
    have t := single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have l : K.degree v ≤ K.edgeFinset.card := by
      rw [← card_incidenceFinset_eq_degree]
      exact card_le_card (K.incidenceFinset_subset _)
    have m : (ext H R v).card + K.degree v + D v = 6 := eq v
    change K.edgeFinset.card + ∑ v, D v ≤ 1 at b
    omega
  let A := univ.filter fun v : R => cost v = 0
  have u : 3 ≤ A.card := by
    have lt : ∑ _ ∈ Aᶜ, 1 ≤ ∑ v ∈ Aᶜ, cost v := sum_le_sum (by
      intro i hi
      have nonzero : cost i ≠ 0 := by simpa [A] using hi
      omega)
    have k := sum_le_sum_of_subset (f := cost) (subset_univ Aᶜ)
    rw [sum_const,smul_eq_mul,mul_one,card_compl,Fintype.card_coe,n] at lt
    omega
  obtain ⟨p,hp⟩ := pick u
  have high (i) : 6 ≤ (ext H R (p i)).card := by
    have z : K.degree (p i) + D (p i) = 0 := (mem_filter.mp (hp i)).2
    have m : (ext H R (p i)).card + K.degree (p i) + D (p i) = 6 := eq _
    omega
  obtain ⟨q,hq⟩ := pick (show 2 ≤ (univ.map p)ᶜ.card by
    rw [card_compl,card_map,card_univ,Fintype.card_fin,Fintype.card_coe,n])
  have sep (i j) : (q i).val ≠ (p j).val := fun d =>
    mem_compl.mp (hq i) (mem_map.mpr ⟨j,mem_univ _,Subtype.ext d.symm⟩)
  have inj (i j) (ne : i ≠ j) : (p i).val ≠ (p j).val := fun h => ne (p.injective (Subtype.ext h))
  exact arrangeSix e (p 0).property (p 1).property (p 2).property (q 0).property (q 1).property
    (inj _ _ (by decide)) (inj _ _ (by decide)) (inj _ _ (by decide)) (sep _ _) (sep _ _) (sep _ _)
    (sep _ _) (sep _ _) (sep _ _) (fun h => (by decide : (0 : Fin 2) ≠ 1) (q.injective (Subtype.ext h)))
    (high _) (high _) (high _) (one _) (one _)

end C10Profile.Six

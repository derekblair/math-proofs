import MathProofs.C10StrongClique.Ports.Main
import MathProofs.C10StrongClique.Contacts.Search
import MathProofs.C10StrongClique.Six.Bridge

/-! If two different vertices outside the support have selected
edges to leaves, they see the same single leaf and each of the other
five centers. This bounds the number of edges missing the centers. -/

namespace C10Profile.Sparse
open Finset Ports Contacts SimpleGraph
open Ports.Cap6 (hairy)

variable {V : Type} {G H : SimpleGraph V}

set_option maxHeartbeats 1000000 in
private theorem intersect (F : Fan G H 6) (free : Free G) (sub : H ≤ G)
    {i j : Fin 6} {x z : V} (ij : i ≠ j) (xz : x ≠ z)
    (ix : G.Adj (F.l i) x) (jz : G.Adj (F.l j) z)
    (ox : F.Out x) (oz : F.Out z) (nx : ∀ h, x ≠ F.l h) (nz : ∀ h, z ≠ F.l h)
    (cx : ∀ k, G.Adj x (F.c k) ∨ G.Adj x (F.l k))
    (cz : ∀ k, G.Adj z (F.c k) ∨ G.Adj z (F.l k)) : False := by
  obtain ⟨p,hp⟩ := Common.pick (show 4 ≤ ({i,j} : Finset (Fin 6))ᶜ.card by
    rw [card_compl]; simp [ij])
  have pi (k) : p k ≠ i := fun e => mem_compl.mp (hp k) (by simp [e])
  have pj (k) : p k ≠ j := fun e => mem_compl.mp (hp k) (by simp [e])
  have ci (k) := F.clique (p k) i (pi k)
  have cj (k) := F.clique (p k) j (pj k)
  have ca := F.clique (p 1) (p 0) (p.injective.ne (by decide))
  have cb := F.clique (p 1) (p 3) (p.injective.ne (by decide))
  have cc := F.clique (p 3) (p 0) (p.injective.ne (by decide))
  have oi (h) := ox h
  have oj (h) := oz h
  rcases cx (p 0) with a|a <;> rcases cz (p 1) with b|b
  · apply Six.cycle free x (F.l i) (F.c i) (F.c (p 2)) (F.c j) (F.l j) z (F.c (p 1)) (F.c (p 3)) (F.c (p 0))
      ix.symm (sub (F.spoke i)).symm (ci 2).symm (cj 2)
      (sub (F.spoke j)) jz b cb cc a.symm
    simp [oi,oj,nx,xz,fun h => (oj h).symm,fun h => (nz h).symm,
      F.sep,fun h k => (F.sep h k).symm,pj,fun k => (pi k).symm,fun k => (pj k).symm,ij]
  · apply Six.cycle free x (F.l i) (F.c i) (F.c j) (F.l j) z (F.l (p 1)) (F.c (p 1)) (F.c (p 3)) (F.c (p 0))
      ix.symm (sub (F.spoke i)).symm (F.clique i j ij)
      (sub (F.spoke j)) jz b (sub (F.spoke (p 1))).symm cb cc a.symm
    simp [oi,oj,nx,nz,xz,fun h => (oj h).symm,fun h => (nz h).symm,
      F.sep,fun h k => (F.sep h k).symm,fun k => (pi k).symm,fun k => (pj k).symm,ij]
  · apply Six.cycle free x (F.l i) (F.c i) (F.c (p 2)) (F.c j) (F.l j) z (F.c (p 1)) (F.c (p 0)) (F.l (p 0))
      ix.symm (sub (F.spoke i)).symm (ci 2).symm (cj 2)
      (sub (F.spoke j)) jz b ca (sub (F.spoke (p 0))) a.symm
    simp [oi,oj,nx,nz,xz,fun h => (oj h).symm,fun h => (nz h).symm,
      F.sep,fun h k => (F.sep h k).symm,pj,fun k => (pi k).symm,fun k => (pj k).symm,ij]
  · apply Six.cycle free x (F.l i) (F.c i) (F.c j) (F.l j) z (F.l (p 1)) (F.c (p 1)) (F.c (p 0)) (F.l (p 0))
      ix.symm (sub (F.spoke i)).symm (F.clique i j ij)
      (sub (F.spoke j)) jz b (sub (F.spoke (p 1))).symm ca (sub (F.spoke (p 0))) a.symm
    simp [oi,oj,nx,nz,xz,fun h => (oj h).symm,fun h => (nz h).symm,
      F.sep,fun h k => (F.sep h k).symm,fun k => (pi k).symm,fun k => (pj k).symm,ij]

variable [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem carriers {c : P 1 ↪ V} {d : ℕ} (r : d = 7 ∨ d = 8 ∨ d = 9)
    (m : Model G H c (graph hairy) (graph hairy)) (e : Excess G H d) : False := by
  classical
  have clique : ∀ i j : Fin 6, i ≠ j →
      graph (n := 1) hairy (side i false) (side j false) = true := by decide +kernel
  let F : Fan G H 6 := {
    c := ⟨fun i => c (side i false),fun i j e =>
      (show Function.Injective (fun i => side (n := 1) i false) by
        unfold Function.Injective; decide) (c.injective e)⟩
    l := ⟨fun i => c (side i true),fun i j e =>
      (show Function.Injective (fun i => side (n := 1) i true) by
        unfold Function.Injective; decide) (c.injective e)⟩
    sep := fun i j e =>
      (show ∀ i j, side (n := 1) i false ≠ side j true by decide) i j (c.injective e)
    clique := fun i j ne => m.low _ _ (clique i j ne)
    spoke := m.pair }
  have split (x : P 1) : ∃ i, c x = F.c i ∨ c x = F.l i := by
    obtain ⟨i,h⟩ := (show ∀ x : P 1, ∃ i, x = side i false ∨ x = side i true by decide) x
    exact ⟨i,h.imp (congrArg c) (congrArg c)⟩
  have indep (i j) : ¬ G.Adj (F.l i) (F.l j) := by
    intro a
    have h := m.high (side i true) (side j true) a
    exact Bool.noConfusion (h.symm.trans ((show ∀ i j, graph (n := 1) hairy
      (side i true) (side j true) = false by decide +kernel) i j))
  have near (i j) (ne : i ≠ j) : ¬ G.Adj (F.l i) (F.c j) := by
    intro a
    have h := m.high (side i true) (side j false) a
    exact Bool.noConfusion (h.symm.trans ((show ∀ i j, i ≠ j → graph (n := 1) hairy
      (side i true) (side j false) = false by decide +kernel) i j ne))
  let R (i : Fin 6) (x : V) := F.Out x ∧ H.Adj (F.l i) x
  have no {i x} (ix : R i x) (j) : x ≠ F.l j := fun h => indep i j (h ▸ e.sub ix.2)
  have touch {i x} (ix : R i x) (j) : G.Adj x (F.c j) ∨ G.Adj x (F.l j) := by
    by_cases h : i = j
    · subst j; exact .inr (e.sub ix.2).symm
    exact ((F.meet e.sub e.strong (F.leaf_out i) ix.1 ix.2 j).resolve_left
      (near i j h)).resolve_left (indep i j)
  have cover : ∃ B : Finset (Sym2 V), B.card ≤ 6 ∧
      ∀ i x, R i x → s(F.l i,x) ∈ B := by
    by_cases more : ∃ i x j z, R i x ∧ R j z ∧ x ≠ z
    · obtain ⟨i,x,j,z,ix,jz,xz⟩ := more
      have one {k h u v} (a : R k u) (b : R h v) (ne : u ≠ v)
          (l : Fin 6) (adj : G.Adj v (F.l l)) : k = l := by
        by_contra kl
        exact intersect F e.free e.sub kl ne (e.sub a.2) adj.symm a.1 b.1 (no a) (no b)
          (touch a) (touch b)
      have ij := one ix jz xz j (e.sub jz.2).symm
      subst j
      have only {k y} (ky : R k y) (l) (a : G.Adj y (F.l l)) : i = l := by
        by_cases eq : x = y
        · subst y; exact one jz ky xz.symm _ a
        exact one ix ky eq _ a
      obtain ⟨t,_,ne⟩ := Six.other
        (show 2 ≤ (univ : Finset (Fin 6)).card by decide) i
      let T := G.neighborFinset (F.c t) \ univ.map F.c
      have small : T.card ≤ 6 := by
        have inc : (univ.erase t).map F.c ⊆ G.neighborFinset (F.c t) ∩ univ.map F.c := by
          intro u hu
          obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
          exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            (F.clique _ _ (mem_erase.mp hv).1.symm),mem_map.mpr ⟨v,mem_univ _,rfl⟩⟩
        have b := card_le_card inc
        rw [card_map,card_erase_of_mem (mem_univ t),card_univ,Fintype.card_fin] at b
        have a := card_inter_add_card_sdiff (G.neighborFinset (F.c t)) (univ.map F.c)
        rw [card_neighborFinset_eq_degree] at a
        have := e.cap (F.c t)
        unfold T
        omega
      refine ⟨T.image (fun y => s(F.l i,y)),card_image_le.trans small,?_⟩
      intro k y ky
      have eq := only ky k (e.sub ky.2).symm
      subst k
      have a := (touch ky t).resolve_right (fun g => ne (only ky t g).symm)
      refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr a.symm,?_⟩,rfl⟩
      rintro q
      obtain ⟨l,_,h⟩ := mem_map.mp q
      exact ky.1 l h.symm
    by_cases someEdge : ∃ i x, R i x
    · obtain ⟨i,x,ix⟩ := someEdge
      refine ⟨univ.image (fun k => s(F.l k,x)),card_image_le.trans (by simp),?_⟩
      intro j z jz
      have eq : z = x := by by_contra n; exact more ⟨j,z,i,x,jz,ix,n⟩
      subst z
      exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    exact ⟨∅,by simp,fun i x ix => (someEdge ⟨i,x,ix⟩).elim⟩
  obtain ⟨B,size,hB⟩ := cover
  have pay (x y : V) (ox : F.Out x) (oy : F.Out y) (xy : H.Adj x y) (hx : ∃ i, x = c i) :
      s(x,y) ∈ B := by
    obtain ⟨u,hu⟩ := hx
    obtain ⟨i,h|h⟩ := split u
    · exact (ox i (hu.trans h)).elim
    rw [hu.trans h] at xy ⊢
    exact hB i y ⟨oy,xy⟩
  have bound := F.count e.sub e.cap B (by
    intro x y ox oy xy
    rcases m.cover xy with a|b
    · exact pay x y ox oy xy a
    · rw [Sym2.eq_swap]; exact pay y x oy ox xy.symm b)
  rw [show Nat.choose 6 2 = 15 by decide] at bound
  have big := e.big
  rcases r with rfl|rfl|rfl <;> norm_num [target] at big <;> omega

end C10Profile.Sparse

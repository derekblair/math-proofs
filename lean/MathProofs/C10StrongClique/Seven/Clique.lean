import MathProofs.C10StrongClique.Seven.Ordered
import MathProofs.C10StrongClique.Exterior

/-! The last support is a seven-clique with private matched leaves.
Any selected edge avoiding the centers joins a leaf to an exterior vertex
meeting at least six centers. Count those vertices in two rows with
at least one common entry. -/

namespace C10Profile.Seven
open Finset

variable {V : Type} {G H : SimpleGraph V} {c : P ↪ V}

private theorem leaf_bound (F : Fan G H 7) (sub : H ≤ G) (strong : StrongEdges G H)
    (free : Free G)
    (privateLeaf : ∀ i j, i ≠ j → ¬ G.Adj (F.l i) (F.c j))
    (indep : ∀ i j, ¬ G.Adj (F.l i) (F.l j)) {z : V}
    (oz : F.Out z) {i} (edge : H.Adj (F.l i) z) :
    ∀ j, i ≠ j → G.Adj z (F.c j) := by
  intro j ne
  rcases F.meet sub strong (F.leaf_out i) oz edge j with h|h|h|h
  · exact (privateLeaf i j ne h).elim
  · exact (indep i j h).elim
  · exact h
  · exact (ne (F.detour4 free (by decide) (F.leaf_out i) oz (F.leaf_out j) (sub edge) h
      (fun e => ne (F.l.injective e)) (sub (F.spoke i)).symm (sub (F.spoke j)).symm)).elim

variable [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}

theorem clique_bound (F : Fan G H 7) (E : Excess G H d)
    (privateLeaf : ∀ i j, i ≠ j → ¬ G.Adj (F.l i) (F.c j))
    (indep : ∀ i j, ¬ G.Adj (F.l i) (F.l j))
    (touch : ∀ x y, F.Out x → F.Out y → H.Adj x y →
      (∃ i, x = F.l i) ∨ (∃ i, y = F.l i)) : False := by
  classical
  have hd := E.high
  have he := E.large
  by_cases someEdge : ∃ i z, F.Out z ∧ H.Adj (F.l i) z
  case neg =>
    have b := F.count E.sub E.cap ∅ (by
      intro x y ox oy xy
      rcases touch _ _ ox oy xy with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact (someEdge ⟨i,_,oy,xy⟩).elim
      · exact (someEdge ⟨i,_,ox,xy.symm⟩).elim)
    rw [card_empty,show Nat.choose 7 2 = 21 by decide] at b
    omega
  obtain ⟨i,z,oz,iz⟩ := someEdge
  obtain ⟨a,b,ia,ib,ab⟩ := (show ∀ i : Fin 7, ∃ a b : Fin 7, i ≠ a ∧ i ≠ b ∧ a ≠ b by decide) i
  let N (j : Fin 7) := (F.outside (F.c j)).erase (F.l j)
  have reach (v : V) (ov : F.Out v) (r : Fin 7) (rv : H.Adj (F.l r) v)
      (j : Fin 7) (rj : r ≠ j) : v ∈ N j := by
    have h := leaf_bound F E.sub E.strong E.free privateLeaf indep ov rv j rj
    exact mem_erase.mpr ⟨fun eq => indep r j (eq ▸ E.sub rv),
      mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,ov⟩⟩
  have na := reach z oz i iz a ia
  have nb := reach z oz i iz b ib
  have nc (j : Fin 7) : (N j).card ≤ d-7 := by
    have m : F.l j ∈ F.outside (F.c j) :=
      mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (E.sub (F.spoke j)),F.leaf_out _⟩
    dsimp only [N]
    rw [card_erase_of_mem m]
    have := F.core_slots E.cap j
    omega
  let U := N a ∪ N b
  have uc : U.card ≤ 2*d-15 := by
    have t := card_union_add_card_inter (N a) (N b)
    have p := card_pos.mpr (show (N a ∩ N b).Nonempty from ⟨z,mem_inter.mpr ⟨na,nb⟩⟩)
    have := nc a
    have := nc b
    unfold U; omega
  let pick (v : V) := if h : ∃ r, H.Adj (F.l r) v then Classical.choose h else (0 : Fin 7)
  let label (v : V) := s(F.l (pick v),v)
  have pay (v : V) (ov : F.Out v) (r : Fin 7) (rv : H.Adj (F.l r) v) :
      s(F.l r,v) ∈ U.image label := by
    have uv : v ∈ U := by
      by_cases ra : r = a
      · exact mem_union_right _ (reach v ov r rv b (ra ▸ ab))
      · exact mem_union_left _ (reach v ov r rv a ra)
    have h : ∃ j, H.Adj (F.l j) v := ⟨r,rv⟩
    have pv : H.Adj (F.l (pick v)) v := by
      dsimp only [pick]; rw [dite_eq_left h]; exact Classical.choose_spec h
    have eq : pick v = r := by
      by_contra ne
      exact ne (F.detour4 E.free (by decide) (F.leaf_out _) ov (F.leaf_out _)
        (E.sub pv) (E.sub rv).symm (fun e => ne (F.l.injective e))
        (E.sub (F.spoke _)).symm (E.sub (F.spoke _)).symm)
    exact mem_image.mpr ⟨v,uv,by dsimp only [label]; rw [eq]⟩
  have h := F.count E.sub E.cap (U.image label) (by
    intro x y ox oy xy
    rcases touch _ _ ox oy xy with ⟨r,rfl⟩|⟨r,rfl⟩
    · exact pay y oy r xy
    · rw [Sym2.eq_swap]; exact pay x ox r xy.symm)
  rw [show Nat.choose 7 2 = 21 by decide] at h
  have : (U.image label).card ≤ U.card := card_image_le
  omega

theorem exclude_last (E : Excess G H d) (M : Model G H c row0) : False := by
  classical
  have up := upper_edges M E.free (avoid_all E) last_row
  have cl : ∀ i j : Fin 7, i ≠ j → conn row0 (i,false) (j,false) = true := by decide +kernel
  have pl : ∀ i j : Fin 7, i ≠ j → conn row0 (i,true) (j,false) = false := by decide +kernel
  have ind : ∀ i j : Fin 7, conn row0 (i,true) (j,true) = false := by decide +kernel
  let F : Fan G H 7 := {
    c := ⟨fun i => c (i,false),fun _ _ e => congrArg Prod.fst (c.injective e)⟩
    l := ⟨fun i => c (i,true),fun _ _ e => congrArg Prod.fst (c.injective e)⟩
    sep := fun i j e => Bool.false_ne_true (congrArg Prod.snd (c.injective e))
    clique := fun i j h => M.edge _ _ (cl i j h)
    spoke := M.pair }
  apply clique_bound F E
    (fun i j ne h => Bool.false_ne_true ((pl i j ne).symm.trans (up _ _ h)))
    (fun i j h => Bool.false_ne_true ((ind i j).symm.trans (up _ _ h)))
  intro x y ox oy xy
  have hit (v) (ov : F.Out v) (nv : ¬ Off c v) : ∃ i, v = F.l i := by
    unfold Off at nv
    push Not at nv
    obtain ⟨⟨i,b⟩,e⟩ := nv
    cases b
    · exact (ov i e).elim
    · exact ⟨i,e⟩
  by_cases hx : Off c x
  · exact .inr (hit y oy ((M.basic E.small).1 xy hx))
  · exact .inl (hit x ox hx)

end C10Profile.Seven

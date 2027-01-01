import MathProofs.HasseJump.BagAtomLocalCover

/-! # Replacing omitted vertices by their neighbors

A cut may remove the omitted vertex itself. Temporarily put it
back, propagate an invariant along the enlarged component and use
the common neighbors to connect every possible exit.
-/

namespace HasseJump.Frontier.Exact.Atoms.Incident
open HasseTreedepth Param Finset
open Slices (names names_mem tag)

variable {P : Poset} {L : ℕ} {B : Finset (Fin P.code.N)} {c : List ℕ}

theorem cut_card (hc : c ∈ cuts P) (A : Finset (Fin P.code.N))
    (all : ∀ a ∈ A, a.val ∈ c) : A.card ≤ 2 := by
  have sub : (names P A).toFinset ⊆ c.toFinset := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    rw [← List.mem_toFinset,row_set] at hv
    exact List.mem_toFinset.mpr (all v hv)
  have le := (card_le_card sub).trans ((List.toFinset_card_le c).trans (cut_length P hc))
  have nd : (names P A).Nodup := (row_nd A).map Fin.val_injective
  rw [List.toFinset_card_of_nodup nd,names,List.length_map,row_length] at le
  exact le

theorem subcut (hc : c ∈ cuts P) (A : Finset (Fin P.code.N))
    (all : ∀ a ∈ A, a.val ∈ c) : names P A ∈ cuts P := by
  refine List.mem_filter.mpr ⟨Slices.rows_mem _ _ _ ?_ ?_,?_⟩
  · rw [names,List.length_map,row_length]
    exact cut_card hc A all
  · intro i hi
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
    exact v.isLt
  have inc : ∀ i ∈ names P A, i ∈ c := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    rw [← List.mem_toFinset,row_set] at hv
    exact all v hv
  have ok := (List.mem_filter.mp hc).2
  simp only [completeBit,List.all_eq_true] at ok ⊢
  exact fun i hi j hj => ok i (inc i hi) j (inc j hj)

theorem exits (hc : c ∈ cuts P) (two : 2 ≤ L) {x y z : Fin P.code.N}
    (leaf : Pairs.Leaf P L x) (xy : HasseAdj P.code.rel x y) (xz : HasseAdj P.code.rel x z)
    (ny : y.val ∉ c) (nz : z.val ∉ c) :
    Slices.label P c y.val = Slices.label P c z.val := by
  have many := two.trans_lt ((Pairs.leaf_iff P L x).mp leaf y z xy xz)
  have hit : ∃ a ∈ Pairs.common P y z, a.val ∉ c := by
    by_contra! all
    exact many.not_ge (cut_card hc _ all)
  obtain ⟨a,ma,na⟩ := hit
  obtain ⟨ya,za⟩ := (Pairs.mem_common P a y z).mp ma
  exact (same_label P ny na ya).trans (same_label P nz na za).symm

theorem reroute (area : Together P B) (hc : c ∈ cuts P) (two : 2 ≤ L)
    {x y b : Fin P.code.N} (mx : x ∈ B) (leaf : Pairs.Leaf P L x)
    (xy : HasseAdj P.code.rel x y) (ny : y.val ∉ c) (mb : b ∈ B) (nb : b.val ∉ c) :
    Slices.label P c y.val = Slices.label P c b.val := by
  by_cases cx : x.val ∈ c
  · let A := univ.filter fun v : Fin P.code.N => v.val ∈ c ∧ v ≠ x
    have mem (v) : v ∈ A ↔ v.val ∈ c ∧ v ≠ x := by simp [A]
    have cut := subcut hc A (fun v m => ((mem v).mp m).1)
    have same : tag P A x = tag P A b := area _ cut x mx
      (by rw [names_mem,mem]; simp) b mb (by rw [names_mem,mem]; simp [nb])
    let f := fun v : Fin P.code.N => v = x ∨ Slices.label P c y.val = Slices.label P c v.val
    have step (u) (nu : u ∉ A) (v) (nv : v ∉ A) (e : HasseAdj P.code.rel u v)
        (h : f u) : f v := by
      by_cases vx : v = x
      · exact .inl vx
      have out : v.val ∉ c := fun m => nv ((mem v).mpr ⟨m,vx⟩)
      apply Or.inr
      by_cases ux : u = x
      · subst u
        exact exits hc two leaf xy e ny out
      exact (Or.resolve_left h ux).trans (same_label P
        (fun m => nu ((mem u).mpr ⟨m,ux⟩)) out e)
    have fb : f b := by
      refine (Slices.constant_on P A f ?_ same (Eq.refl _)).mp (.inl rfl)
      intro u _ v e
      rcases e with rfl | ⟨⟨nu,nv⟩,edge⟩
      · exact Iff.rfl
      exact ⟨step _ nu _ nv edge,step _ nv _ nu (Or.symm edge)⟩
    exact Or.resolve_left fb (fun e => nb (e.symm ▸ cx))
  exact (same_label P ny cx (Or.symm xy)).trans (area c hc x mx cx b mb nb)

theorem number_bound (P : Poset) (L : ℕ) (hi : treewidth (HasseAdj P.code.rel) ≤ L)
    (two : 2 ≤ L) : number P ≤ max 2 (largest P L) := by
  classical
  obtain ⟨D⟩ := treewidth_attained (HasseAdj P.code.rel)
  obtain ⟨r,h⟩ := Frontier.complete _ _ D
  refine number_le P fun B area => ?_
  by_cases few : B.card ≤ 2
  · exact ⟨B,fun _ m _ _ => .inl m,few.trans (le_max_left _ _)⟩
  let C := univ.filter fun y : Fin P.code.N =>
    ¬ Pairs.Leaf P L y ∧ (y ∈ B ∨ ∃ x ∈ B, Pairs.Leaf P L x ∧ HasseAdj P.code.rel x y)
  have cover : Covers P B C := by
    intro x mx y e
    by_cases leaf : Pairs.Leaf P L x
    · exact .inr (mem_filter.mpr ⟨mem_univ _,Pairs.independent h hi leaf e,.inr ⟨x,mx,leaf,e⟩⟩)
    exact .inl (mem_filter.mpr ⟨mem_univ _,leaf,.inl mx⟩)
  refine ⟨C,cover,(retained_bound P L ?_ (fun _ m => (mem_filter.mp m).2.1)).trans
    (le_max_right _ _)⟩
  intro c hc
  have survives : ∃ b ∈ B, b.val ∉ c := by
    by_contra! all
    exact few (cut_card hc B all)
  obtain ⟨b,mb,nb⟩ := survives
  have same (y) (my : y ∈ C) (ny : y.val ∉ c) :
      Slices.label P c y.val = Slices.label P c b.val := by
    rcases (mem_filter.mp my).2.2 with m | ⟨x,mx,leaf,e⟩
    · exact area c hc y m ny b mb nb
    exact reroute area hc two mx leaf e ny mb nb
  exact fun u mu nu v mv nv => (same u mu nu).trans (same v mv nv).symm

theorem le_population (P : Poset) (two : 2 ≤ treewidth (HasseAdj P.code.rel)) :
    number P ≤ population P :=
  (number_bound P _ le_rfl two).trans (max_le (two.trans (width_population P)) le_rfl)

end HasseJump.Frontier.Exact.Atoms.Incident

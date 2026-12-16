namespace ChartGates
open OppositeHexAtlas ChartRename
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]

theorem mixed_flower_append_normalized (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    (F : Chart) (P : Face) (f : Nat→V) (n a b : Nat) (v : Fin n→V)
    (ha : a∈vs F) (hb : b∈vs F)
    (hf : ∀ x∈vs F,∀ y∈vs F,f x=f y→x=y)
    (hv : ∀ i j, v i=v j→i=j) (forbidden : ∀ x∈P,∀ i, f x≠v i)
    (rules : MixedFlowerRules G.Adj ((F.map (·.map f)) ++ [f a :: List.ofFn v ++ [f b]])) :
    ∃ q∈PentFlower.forms F P n a b, ∃ g : Nat→V,
      (∀ x∈vs F, g x=f x) ∧
      q.map g=(f a :: List.ofFn v ++ [f b]) ∧
      (∀ x∈(F++[q]).flatten,∀ y∈(F++[q]).flatten,g x=g y→x=y) ∧
      (∀ x y, ed x y∈es (F++[q])→G.Adj (g x) (g y)) := by
  classical
  let old := vs F
  let z := old.foldl max 0+1
  let C : Fin n→Nat := code old f v z
  let q : Face := a :: List.ofFn C ++ [b]
  let g := extend f v z
  have hZ : ∀ x∈old, x<z := by
    intro x hx
    have h := foldmax_mem old 0 x hx
    omega
  have hold : ∀ x∈old, g x=f x := extend_old old f v z hZ
  have hs (i : Fin n) : C i∈PentFlower.slots F P i.val := by
    rcases code_admits old f v z i with ⟨hm,he⟩ | ⟨hc,_⟩
    · apply List.mem_append_left
      refine List.mem_filter.mpr ⟨hm,?_⟩
      cases ht : P.contains (C i)
      · rfl
      · exact False.elim (forbidden (C i) (List.contains_iff_mem.mp ht) i he)
    · exact List.mem_append_right _ (List.mem_singleton.mpr hc)
  have hq : q.map g=(f a :: List.ofFn v ++ [f b]) := by
    have eqV : (List.ofFn C).map g = List.ofFn v := by
      rw [List.map_ofFn]
      congr 1
      funext i
      exact extend_code old f v z hZ i
    simp [q,hold a ha,hold b hb,eqV]
  have hOld : F.map (·.map g) = F.map (·.map f) := by
    apply List.map_congr_left
    intro p hp
    apply List.map_congr_left
    intro x hx
    exact hold x ((mem_dedup _ _).mpr (List.mem_flatten.mpr ⟨p,hp,hx⟩))
  have H : (F++[q]).map (·.map g)=(F.map (·.map f))++[f a :: List.ofFn v ++ [f b]] := by
    simp [hOld,hq]
  have used : ∀ x∈(F++[q]).flatten, Used old f v z x := by
    intro x hx
    rw [List.flatten_append] at hx
    rcases List.mem_append.mp hx with hx|hx
    · exact .inl ((mem_dedup _ _).mpr hx)
    · simp only [List.flatten_cons,List.flatten_nil,List.append_nil,q,List.mem_cons,
        List.mem_append,List.mem_ofFn,List.not_mem_nil,or_false] at hx
      rcases hx with (rfl|hx)|rfl
      · exact .inl ha
      · exact .inr hx
      · exact .inl hb
  have inj : ∀ x∈(F++[q]).flatten,∀ y∈(F++[q]).flatten,g x=g y→x=y := by
    intro x hx y hy
    exact extend_inj old f v z hZ hf hv x y (used x hx) (used y hy)
  have hr := H.symm ▸ rules
  have gate := mixed_flower_gate_reflect (F++[q]) g G.Adj (fun _ _ h => G.symm h) hd inj hr
  have mem : q∈PentFlower.forms F P n a b := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨List.ofFn C,PentFlower.mem_choices F P n C hs,rfl⟩,gate⟩
  exact ⟨q,mem,g,hold,hq,inj,loose_edges_preserved _ _ _ (fun _ _ h => G.symm h) hr.adjacency⟩

#print axioms mixed_flower_append_normalized
end ChartGates

namespace ChartGates
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem adjacent_pentagons_C8 (G : SimpleGraph V) (r s : List V)
    (lr : r.length=5) (ls : s.length=5) (nr : r.Nodup) (ns : s.Nodup)
    (pr : ProperFaces r s) (x y : V) (er : Touch r x y) (es : Touch s x y)
    (ar : ∀ a b, (a,b)∈rawPairs r → G.Adj a b)
    (as' : ∀ a b, (a,b)∈rawPairs s → G.Adj a b) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ c.length=8 := by
  obtain ⟨a,b,c,hr⟩ := orient_five_edge r lr x y er
  obtain ⟨d,e,f,hs⟩ := orient_five_edge s ls x y es
  let R := [x,a,b,c,y]
  let S := [x,d,e,f,y]
  have hR : R.Nodup := hr.vertices.nodup_iff.mpr nr
  have hS : S.Nodup := hs.vertices.nodup_iff.mpr ns
  have hpr : ProperFaces R S := proper_oriented hr hs nr pr
  have xy : x≠y := by
    intro h
    exact (List.nodup_cons.mp hR).1 (by simp [R,h])
  have ja : ∀ t∈[a,b,c], t≠x ∧ t≠y := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    simp only [R,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hR
    rcases ht with rfl|rfl|rfl <;> grind
  have dj : ∀ t∈[a,b,c], ∀ z∈[d,e,f], t≠z := by
    intro t ht z hz he
    subst z
    exact proper_has_no_third R S x y t (by simp [R]) (by simp [R])
      (by simp only [R,List.mem_cons,List.not_mem_nil,or_false] at ht ⊢; tauto)
      (by simp [S]) (by simp [S])
      (by simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢; tauto)
      xy (Ne.symm (ja t ht).1) (Ne.symm (ja t ht).2) hpr
  have nd : [a,b,c,y,f,e,d,x].Nodup := by
    have k₁ := dj a (by simp)
    have k₂ := dj b (by simp)
    have k₃ := dj c (by simp)
    have ad := k₁ d (by simp); have ae := k₁ e (by simp); have af := k₁ f (by simp)
    have bd := k₂ d (by simp); have be := k₂ e (by simp); have bf := k₂ f (by simp)
    have cd := k₃ d (by simp); have ce := k₃ e (by simp); have cf := k₃ f (by simp)
    simp only [R,S,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hR hS ⊢
    grind
  have ra (u v : V) (h : Touch R u v) : G.Adj u v := by
    rcases (hr.touch_iff u v).mp h with h|h
    · exact ar _ _ h
    · exact G.symm (ar _ _ h)
  have sa (u v : V) (h : Touch S u v) : G.Adj u v := by
    rcases (hs.touch_iff u v).mp h with h|h
    · exact as' _ _ h
    · exact G.symm (as' _ _ h)
  have xa := ra x a (.inl (by simp [R,rawPairs]))
  have ab := ra a b (.inl (by simp [R,rawPairs]))
  have bc := ra b c (.inl (by simp [R,rawPairs]))
  have cy := ra c y (.inl (by simp [R,rawPairs]))
  have yf := sa y f (.inr (by simp [S,rawPairs]))
  have fe := sa f e (.inr (by simp [S,rawPairs]))
  have ed := sa e d (.inr (by simp [S,rawPairs]))
  have dx := sa d x (.inr (by simp [S,rawPairs]))
  let w : G.Walk a x := .cons ab (.cons bc (.cons cy (.cons yf (.cons fe (.cons ed (.cons dx .nil))))))
  have hb : x≠b := by
    intro h
    exact (List.nodup_cons.mp hR).1 (by simp [R,h])
  exact ⟨x,.cons xa w,OppositeHexAtlas.simple_close_cons G xa w rfl nd hb,rfl⟩

#print axioms adjacent_pentagons_C8
end ChartGates

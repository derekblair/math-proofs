namespace OppositeHexAtlas
universe u
variable {V : Type u} (G : SimpleGraph V)
theorem short_literal_to_walk (F : Chart) (p : Face)
    (hlen : 3 ≤ p.length) (hd : p.Nodup) (hw : ∀ e∈fed p, e∈es F) (f : Nat → V)
    (hi : ∀ a, (∃ b, ed a b ∈ es F) → ∀ b, (∃ c, ed b c ∈ es F) → f a = f b → a = b)
    (he : ∀ a b, ed a b ∈ es F → G.Adj (f a) (f b)) :
    ∃ u, ∃ w : G.Walk u u, w.IsCycle ∧ w.length = p.length := by
  cases p with
  | nil => simp at hlen
  | cons a p =>
    cases p with
    | nil => simp at hlen
    | cons b p =>
      cases p with
      | nil => simp at hlen
      | cons c cs =>
        have hadj : ∀ m n, ed m n ∈ chainEdges a (b::c::cs) a →
            G.Adj (f m) (f n) := by
          intro m n hm; apply he m n; apply hw; rw [fed_chain]; exact hm
        have hfirst := hadj a b (by simp [chainEdges])
        obtain ⟨q,hq⟩ := build_walk G f b (c::cs) a (fun m n hm =>
          hadj m n (List.mem_cons_of_mem _ hm))
        have endpoints : ∀ x ∈ (a::b::c::cs), ∃ y, ed x y ∈ es F := by
          intro x hx
          obtain ⟨y,hy⟩ := chain_outgoing a (b::c::cs) a x hx
          exact ⟨y,hw _ ((fed_chain a (b::c::cs)).symm ▸ hy)⟩
        have hmap : ((a::b::c::cs).map f).Nodup :=
          hd.map_on (fun m hm n hn h => hi m (endpoints m hm) n (endpoints n hn) h)
        have hr : (f b::f c::(cs.map f ++ [f a])).Nodup := by
          have hroll := (List.nodup_append_comm (l₁ := [f a])
            (l₂ := (b::c::cs).map f)).mp (by simpa using hmap)
          simpa using hroll
        have hne : f a ≠ f c := fun h => (List.nodup_cons.mp hmap).1 (by simp [h])
        have hs : q.support = f b::f c::(cs.map f ++ [f a]) := by simpa using hq
        refine ⟨f a,.cons hfirst q,simple_close_cons G hfirst q hs hr hne,?_⟩
        have hl := q.length_support
        rw [hq] at hl
        simp only [List.length_map,List.length_append,List.length_cons,List.length_nil,
          SimpleGraph.Walk.length_cons] at hl ⊢
        omega
#print axioms short_literal_to_walk
end OppositeHexAtlas

namespace ChartGates
open OppositeHexAtlas ChartRename
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]

theorem loose_edges_preserved [BEq V] (F : Chart) (f : Nat→V) (R : V→V→Prop)
    (hR : ∀ a b, R a b→R b a)
    (h : ∀ p∈F.map (·.map f), ∀ a b, (a,b)∈rawPairs p → R a b) :
    ∀ a b, ed a b∈es F → R (f a) (f b) := by
  intro a b he
  obtain ⟨p,hp,hf⟩ := List.mem_flatMap.mp ((mem_dedup _ _).mp he)
  obtain ⟨⟨u,v⟩,hm,heq⟩ := List.mem_map.mp hf
  have hr : (f u,f v)∈rawPairs (p.map f) := by
    rw [raw_map]
    exact List.mem_map.mpr ⟨(u,v),hm,rfl⟩
  have hadj := h (p.map f) (List.mem_map.mpr ⟨p,hp,rfl⟩) (f u) (f v) hr
  rcases eq_edge_cases u v a b heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hadj
  · exact hR _ _ hadj


theorem numeric_touch_transfers (f : Nat → V) (p : Face) (a b : Nat)
    (h : ed a b ∈ fed p) : Touch (p.map f) (f a) (f b) := by
  obtain ⟨⟨x,y⟩,hm,heq⟩ := List.mem_map.mp h
  have hr : (f x,f y)∈rawPairs (p.map f) := by
    rw [raw_map]
    exact List.mem_map.mpr ⟨(x,y),hm,rfl⟩
  rcases eq_edge_cases x y a b heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl hr
  · exact .inr hr

theorem numeric_proper_transfers (f : Nat → V) (p q : Face)
    (hi : ∀ x∈p, ∀ y∈q, f x=f y → x=y)
    (h : properPair p q = true) : ProperFaces (p.map f) (q.map f) := by
  unfold ProperFaces
  rw [shared_map f p q hi]
  unfold properPair at h
  generalize hk : p.filter (fun x => q.contains x) = t at h ⊢
  rcases t with _ | ⟨a,t⟩
  · trivial
  rcases t with _ | ⟨b,t⟩
  · trivial
  rcases t with _ | ⟨c,t⟩
  · change ((fed p).contains (ed a b) && (fed q).contains (ed a b)) = true at h
    simp only [Bool.and_eq_true] at h
    exact ⟨numeric_touch_transfers f p a b (List.contains_iff_mem.mp h.1),
      numeric_touch_transfers f q a b (List.contains_iff_mem.mp h.2)⟩
  · simp at h

theorem edge_left_mem_flat (F : Chart) (x y : Nat) (h : ed x y∈es F) : x∈F.flatten := by
  obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp ((mem_dedup _ _).mp h)
  obtain ⟨⟨a,b⟩,hab,heq⟩ := List.mem_map.mp he
  have hmem := raw_endpoints p a b hab
  rcases eq_edge_cases a b x y heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact List.mem_flatten.mpr ⟨p,hp,hmem.1⟩
  · exact List.mem_flatten.mpr ⟨p,hp,hmem.2⟩


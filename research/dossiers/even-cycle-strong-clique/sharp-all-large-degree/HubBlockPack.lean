import CoverBlockGlue

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

structure HubBlock (V : Type*) where
  a : V
  h : V
  b : V
  extra : Option (V × V)

def HubBlock.word (w : HubBlock V) : List V :=
  match w.extra with
  | none => [w.a,w.h,w.b]
  | some (x,y) => [w.a,x,w.h,y,w.b]

def HubBlock.outside (w : HubBlock V) : List V :=
  match w.extra with
  | none => []
  | some (x,y) => [x,y]

def hubEndpoints (w : List (HubBlock V)) : List V :=
  w.flatMap (fun x ↦ [x.a,x.b])

def hubConnectors (w : List (HubBlock V)) : List V :=
  w.flatMap HubBlock.outside

/-- Once hub endpoint and connector assignments are given, all ordinary and
doubled routes are certified as a disjoint collection. The clique use is
exactly twice the number of hubs, regardless of their types. -/
theorem packed_hub_words (G : SimpleGraph V) (L H Z : Finset V)
    (hLH : Disjoint L H) (hLZ : Disjoint L Z) (hHZ : Disjoint H Z)
    (w : List (HubBlock V))
    (hd : ∀ x ∈ w, x.a ∈ L ∧ x.b ∈ L ∧ x.h ∈ H ∧
      (∀ a ∈ x.outside, a ∈ Z) ∧ (x.word.IsChain G.Adj))
    (hnL : (hubEndpoints w).Nodup) (hnH : (w.map HubBlock.h).Nodup)
    (hnZ : (hubConnectors w).Nodup) :
    (∀ p ∈ w.map HubBlock.word, AnchoredBlock G.Adj L p) ∧
      (w.map HubBlock.word).flatten.Nodup ∧
      ((w.map HubBlock.word).flatten.toFinset ∩ L).card = 2*w.length ∧
      (w.map HubBlock.word).flatten.length = 3*w.length+(hubConnectors w).length ∧
      (∀ a ∈ (w.map HubBlock.word).flatten, a ∈ L ∨ a ∈ H ∨ a ∈ Z) := by
  have hAB : ∀ {a : V}, a ∈ L → a ∉ H := fun ha hb ↦ Finset.disjoint_left.mp hLH ha hb
  have hBA : ∀ {a : V}, a ∈ H → a ∉ L := fun ha hb ↦ Finset.disjoint_left.mp hLH hb ha
  have hAC : ∀ {a : V}, a ∈ L → a ∉ Z := fun ha hb ↦ Finset.disjoint_left.mp hLZ ha hb
  have hCA : ∀ {a : V}, a ∈ Z → a ∉ L := fun ha hb ↦ Finset.disjoint_left.mp hLZ hb ha
  have hBC : ∀ {a : V}, a ∈ H → a ∉ Z := fun ha hb ↦ Finset.disjoint_left.mp hHZ ha hb
  have hCB : ∀ {a : V}, a ∈ Z → a ∉ H := fun ha hb ↦ Finset.disjoint_left.mp hHZ hb ha
  have hlocal : ∀ x ∈ w, AnchoredBlock G.Adj L x.word ∧
      (x.word.filter (fun a ↦ decide (a ∈ L))) = [x.a,x.b] ∧
      (x.word.filter (fun a ↦ decide (a ∈ H))) = [x.h] ∧
      (x.word.filter (fun a ↦ decide (a ∈ Z))) = x.outside ∧
      x.word.length = 3+x.outside.length ∧
      (∀ a ∈ x.word, a ∈ L ∨ a ∈ H ∨ a ∈ Z) := by
    intro x hx
    obtain ⟨ha,hb,hh,hz,hch⟩ := hd x hx
    rcases x with ⟨a,h,b,e⟩
    cases e with
    | none =>
      refine ⟨⟨by simp [HubBlock.word],hch,by simp [HubBlock.word,ha],
        by simp [HubBlock.word,hb]⟩,?_,?_,?_,rfl,?_⟩
      · simp [HubBlock.word,ha,hb,hBA hh]
      · simp [HubBlock.word,hh,hAB ha,hAB hb]
      · simp [HubBlock.word,HubBlock.outside,hAC ha,hAC hb,hBC hh]
      · simp only [HubBlock.word,List.mem_cons,List.not_mem_nil,or_false]
        rintro v (rfl|rfl|rfl)
        · exact Or.inl ha
        · exact Or.inr (Or.inl hh)
        · exact Or.inl hb
    | some p =>
      rcases p with ⟨u,v⟩
      have hu : u ∈ Z := hz u (by simp [HubBlock.outside])
      have hv : v ∈ Z := hz v (by simp [HubBlock.outside])
      refine ⟨⟨by simp [HubBlock.word],hch,by simp [HubBlock.word,ha],
        by simp [HubBlock.word,hb]⟩,?_,?_,?_,rfl,?_⟩
      · simp [HubBlock.word,ha,hb,hBA hh,hCA hu,hCA hv]
      · simp [HubBlock.word,hh,hAB ha,hAB hb,hCB hu,hCB hv]
      · simp [HubBlock.word,HubBlock.outside,hu,hv,hAC ha,hAC hb,hBC hh]
      · simp only [HubBlock.word,List.mem_cons,List.not_mem_nil,or_false]
        rintro x (rfl|rfl|rfl|rfl|rfl)
        · exact Or.inl ha
        · exact Or.inr (Or.inr hu)
        · exact Or.inr (Or.inl hh)
        · exact Or.inr (Or.inr hv)
        · exact Or.inl hb
  have hglobal : ∀ t : List (HubBlock V), (∀ x ∈ t, x ∈ w) →
      ((t.map HubBlock.word).flatten.filter (fun a ↦ decide (a ∈ L))) = hubEndpoints t ∧
      ((t.map HubBlock.word).flatten.filter (fun a ↦ decide (a ∈ H))) = t.map HubBlock.h ∧
      ((t.map HubBlock.word).flatten.filter (fun a ↦ decide (a ∈ Z))) = hubConnectors t ∧
      (t.map HubBlock.word).flatten.length = 3*t.length+(hubConnectors t).length := by
    intro t
    induction t with
    | nil => intro _; exact ⟨rfl,rfl,rfl,rfl⟩
    | cons x t ih =>
      intro hT
      obtain ⟨_,h1,h2,h3,h4,_⟩ := hlocal x (hT x (by simp))
      obtain ⟨ht1,ht2,ht3,ht4⟩ := ih (fun y hy ↦ hT y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons,List.flatten_cons,List.filter_append,List.length_append,
        List.length_cons,hubEndpoints,hubConnectors,List.flatMap_cons] at *
      refine ⟨by rw [h1,ht1],by rw [h2,ht2]; rfl,by rw [h3,ht3],?_⟩
      omega
  obtain ⟨h1,h2,h3,h4⟩ := hglobal w (by intro x hx; exact hx)
  have hsupport : ∀ a ∈ (w.map HubBlock.word).flatten, a ∈ L ∨ a ∈ H ∨ a ∈ Z := by
    intro a ha
    obtain ⟨p,hp,ha'⟩ := List.mem_flatten.mp ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (hlocal x hx).2.2.2.2.2 _ ha'
  have hN := nodup_of_three_finset_filters L H Z _ hsupport
    (h1.symm ▸ hnL) (h2.symm ▸ hnH) (h3.symm ▸ hnZ)
  have hF : (w.map HubBlock.word).flatten.toFinset ∩ L = (hubEndpoints w).toFinset := by
    ext a
    rw [← h1]
    simp only [Finset.mem_inter,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  have hlen (t : List (HubBlock V)) : (hubEndpoints t).length = 2*t.length := by
    induction t with
    | nil => rfl
    | cons x t ih =>
      change (x.a::x.b::hubEndpoints t).length = 2*(x::t).length
      simp only [List.length_cons,ih]
      omega
  refine ⟨?_,hN,?_,h4,hsupport⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (hlocal x hx).1
  · rw [hF,List.toFinset_card_of_nodup hnL,hlen]

#print axioms packed_hub_words
end StrongCliqueWeighted
